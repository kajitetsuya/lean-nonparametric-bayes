/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SampleWindow
public import NonparametricBayes.PolyaTree.PathRisk
public import NonparametricBayes.PolyaTree.TreeKL

/-! # Tree likelihood on a finite observation window
GV (2017), Theorem 3.21, pp. 49–50. The paths are labeled and
the likelihood is a product over nodes, with no combinatorial
factor for the order of the observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace NonparametricBayes

/-- An array of split probabilities, with one pair for each finite binary word. -/
abbrev SplitArray := List Bool → Bool → ℝ
/-- A sample of `n` infinite binary paths. -/
abbrev TreeData (n : ℕ) := Fin n → ℕ → Bool

variable {n k : ℕ}

def binaryTreeExperiment (n : ℕ) : Kernel SplitArray (TreeData n) :=
  finiteExperiment (fun _ => dirichletTree Bool)

instance isMarkovKernel_binaryTreeExperiment (n : ℕ) : IsMarkovKernel (binaryTreeExperiment n) := by
  unfold binaryTreeExperiment;infer_instance

theorem routedLabels_window_eq {x y : TreeData n} {l : List Bool}
    (hy : y ∈ windowCell x k) (hl : l.length < k) :
    routedLabels y l = routedLabels x l := by
  rw [windowCell_eq] at hy
  have he (i : Fin n) :
      (if pathNode (y i) l.length = l then some (y i l.length) else none) =
      (if pathNode (x i) l.length = l then some (x i l.length) else none) := by
    have hu := hy i (mem_univ _)
    rw [hu l.length hl,(pathCell_iff (x i) (y i) l.length).mp
      (fun j hj => hu j (hj.trans hl))]
  unfold routedLabels
  have h1 (z : TreeData n) : List.ofFn z = (List.finRange n).map z := List.ofFn_eq_map
  rw [h1 y,h1 x,List.filterMap_map,List.filterMap_map]
  exact congrArg (fun f : Fin n → Option Bool => (List.finRange n).filterMap f) (funext he)

def nodeFactor (x : ℕ → Bool) (l : List Bool) (p : Bool → ℝ) :=
  if pathNode x l.length = l then ENNReal.ofReal (p (x l.length)) else 1

theorem prod_eq_categoricalWeight (x : TreeData n) (l : List Bool) (p : Bool → ℝ) :
    (∏ i, nodeFactor (x i) l p) = categoricalWeight (routedLabels x l) p := by
  induction n with
  | zero => simp [routedLabels,categoricalWeight]
  | succ n ih =>
    rw [Fin.prod_univ_succ,ih (fun j => x j.succ)]
    by_cases h : pathNode (x 0) l.length = l
    · simp [nodeFactor,h,categoricalWeight,routedLabels,List.ofFn_succ]
    simp [nodeFactor,h,categoricalWeight,routedLabels,List.ofFn_succ]

theorem prod_shallowNodes_eq_prod_range (x : ℕ → Bool) (k : ℕ) (u : SplitArray) :
    (∏ l ∈ shallowNodes Bool k, nodeFactor x l (u l)) =
      ∏ i ∈ Finset.range k, ENNReal.ofReal (u (pathNode x i) (x i)) := by
  classical
  have hs : (Finset.range k).image (pathNode x) ⊆ shallowNodes Bool k := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    simpa [shallowNodes,length_pathNode_eq] using hi
  rw [← Finset.prod_subset hs,Finset.prod_image (pathNode_injective x).injOn]
  · simp [nodeFactor,length_pathNode_eq]
  intro l hl hn
  apply ite_eq_right
  intro he
  exact hn (Finset.mem_image.mpr ⟨l.length,Finset.mem_range.mpr
    (by simpa [shallowNodes] using hl),he⟩)

theorem ae_tree_window_likelihood_eq {a : List Bool → Bool → ℝ≥0} (ha : ∀ l i, 0 < a l i)
    (x : TreeData n) (k : ℕ) :
    ∀ᵐ u ∂treePrior a,
      binaryTreeExperiment n u (windowCell x k) =
        ∏ l ∈ shallowNodes Bool k, categoricalWeight (routedLabels x l) (u l) := by
  have h (l : List Bool) : ∃ i, 0 < a l i := ⟨false,ha _ _⟩
  filter_upwards [ae_onFace_treePrior h] with u hu
  rw [windowCell_eq,binaryTreeExperiment,finiteExperiment_apply,Measure.pi_pi]
  simp_rw [← prod_eq_categoricalWeight]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_shallowNodes_eq_prod_range,dirichletTree,measure_splitTree_pathCell_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ => measure_nodeChoice_singleton_eq (hu _) _

def updatedNodeShape (a : List Bool → Bool → ℝ≥0) (y : TreeData n) (l : List Bool) (b : Bool) :=
  a l b + ((routedLabels y l).count b : ℝ≥0)

def updatedNode (a : List Bool → Bool → ℝ≥0) (n : ℕ) (l : List Bool) : Kernel (TreeData n) (Bool → ℝ) where
  toFun y := dirichletLaw (updatedNodeShape a y l)
  measurable' := by
    refine measurable_of_window (k := l.length+1) fun x y hy => ?_
    apply congrArg dirichletLaw
    funext j
    rw [updatedNodeShape,updatedNodeShape,routedLabels_window_eq hy (Nat.lt_succ_self l.length)]

instance isMarkovKernel_updatedNode (a : List Bool → Bool → ℝ≥0) (n : ℕ) (l : List Bool) :
    IsMarkovKernel (updatedNode a n l) := by
  constructor
  intro y
  change IsProbabilityMeasure (dirichletLaw (updatedNodeShape a y l))
  infer_instance

def updatedTree (a : List Bool → Bool → ℝ≥0) (n : ℕ) : Kernel (TreeData n) SplitArray :=
  independentKernel (updatedNode a n)

instance isMarkovKernel_updatedTree (a : List Bool → Bool → ℝ≥0) (n : ℕ) :
    IsMarkovKernel (updatedTree a n) := by
  unfold updatedTree;infer_instance

theorem updatedTree_apply (a : List Bool → Bool → ℝ≥0) (y : TreeData n) :
    updatedTree a n y = treePrior (updatedNodeShape a y) := rfl

end NonparametricBayes

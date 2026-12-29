/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeSplitDeviation

/-! # The flow of posterior mean probabilities
Castillo (2017), Theorems 2–3, pp. 2079–2081. Mean path
probabilities split by the ratios of the posterior shapes.
The identity holds at each labeled sample, with no conditioning
on a positive probability value of the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

def meanTreeLaw (a : List Bool → Bool → ℝ≥0) :=
  dirichletTree Bool ∘ₘ treePrior a

theorem isProbabilityMeasure_meanTreeLaw (a : List Bool → Bool → ℝ≥0) :
    IsProbabilityMeasure (meanTreeLaw a) := by
  unfold meanTreeLaw
  infer_instance

theorem measure_meanTreeLaw_pathCell_eq_prod_range {a : List Bool → Bool → ℝ≥0}
    (ha : ∀ l, ∃ i, 0 < a l i)
    (x : ℕ → Bool) (n : ℕ) :
    meanTreeLaw a (pathCell x n) =
      ∏ i ∈ Finset.range n, splitMean (a (pathNode x i)) (x i) := by
  rw [meanTreeLaw,Measure.bind_apply (measurableSet_pathCell _ _) (dirichletTree Bool).aemeasurable]
  exact dirichletTree_mean_eq ha _ _

theorem meanTreeLaw_child_eq {a : List Bool → Bool → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    (l : List Bool) (b : Bool) :
    binaryMass (meanTreeLaw a) (b::l) =
      binaryMass (meanTreeLaw a) l*((a l b:ℝ)/((∑ j, a l j : ℝ≥0):ℝ)) := by
  obtain ⟨x,hx⟩ := binaryCell_nonempty (b::l)
  have hxl := hx
  rw [binaryCell_cons] at hxl
  have h₀ := binaryCell_eq_pathCell x l.length
  have h₁ := binaryCell_eq_pathCell x (l.length+1)
  rw [show pathNode x l.length = l from hxl.1] at h₀
  rw [show pathNode x (l.length+1) = b::l from hx] at h₁
  unfold binaryMass Measure.real
  rw [h₀,h₁,measure_meanTreeLaw_pathCell_eq_prod_range ha,
      measure_meanTreeLaw_pathCell_eq_prod_range ha,Finset.prod_range_succ,
    show pathNode x l.length = l from hxl.1,show x l.length = b from hxl.2,
    ENNReal.toReal_mul,splitMean,ENNReal.toReal_div,ENNReal.coe_toReal,ENNReal.coe_toReal]

theorem binaryFlow_meanTreeLaw {a : List Bool → Bool → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i) :
    BinaryFlow (binaryMass (meanTreeLaw a))
      (fun l => (a l false:ℝ)/((∑ j, a l j : ℝ≥0):ℝ)) := by
  have hi := isProbabilityMeasure_meanTreeLaw a
  have h := binaryFlow_binaryMass (meanTreeLaw a)
  refine ⟨h.1,?_⟩
  intro l
  obtain ⟨i,hi'⟩ := ha l
  have hle (b) : a l b ≤ ∑ j, a l j :=
    Finset.single_le_sum (f := a l) (fun j _ => by positivity) (Finset.mem_univ b)
  have hp : 0 < ((∑ j, a l j : ℝ≥0):ℝ) := by exact_mod_cast hi'.trans_le (hle i)
  obtain ⟨hn,_,hl,hr⟩ := h.2 l
  have he := meanTreeLaw_child_eq ha l false
  refine ⟨hn,⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hle false)⟩,he,?_⟩
  linarith

variable {a : ℕ → ℝ≥0} {n : ℕ}

def posteriorSplit (a : ℕ → ℝ≥0) (y : TreeData n) (l : List Bool) :=
  ((a l.length:ℝ)+visits y (false::l))/(2*(a l.length:ℝ)+visits y l)

def meanPosteriorLaw (a : ℕ → ℝ≥0) (y : TreeData n) :=
  meanTreeLaw (updatedNodeShape (symmetricShapes a) y)

theorem binaryFlow_meanPosteriorLaw (ha : ∀ j, 0 < a j) (y : TreeData n) :
    BinaryFlow (binaryMass (meanPosteriorLaw a y)) (posteriorSplit a y) := by
  have hh : ∀ l, ∃ i, 0 < updatedNodeShape (symmetricShapes a) y l i := fun l =>
    ⟨false,add_pos_of_pos_of_nonneg (ha _) (by positivity)⟩
  have he (l) : posteriorSplit a y l =
      ((updatedNodeShape (symmetricShapes a) y l false:ℝ)/
        ((∑ j, updatedNodeShape (symmetricShapes a) y l j : ℝ≥0):ℝ)) := by
    change _ = (updatedSplit a y l false:ℝ)/((∑ j, updatedSplit a y l j : ℝ≥0):ℝ)
    rw [updatedSplit_total_eq]
    simp only
        [updatedSplit,NNReal.coe_add,NNReal.coe_natCast,count_routedLabels_eq_visits,posteriorSplit]
  rw [funext he]
  exact binaryFlow_meanTreeLaw hh

theorem meanPosteriorLaw_apply (a : ℕ → ℝ≥0) (y : TreeData n) {S : Set (ℕ → Bool)}
    (hs : MeasurableSet S) :
    meanPosteriorLaw a y S =
      ∫⁻ u, dirichletTree Bool u S ∂updatedTree (symmetricShapes a) n y := by
  rw [meanPosteriorLaw,meanTreeLaw,Measure.bind_apply hs (dirichletTree Bool).aemeasurable,
    updatedTree_apply]

end NonparametricBayes

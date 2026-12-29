/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.LevelVariation
public import NonparametricBayes.PolyaTree.TreePrefix
public import NonparametricBayes.PolyaTree.TreeDensity
public import NonparametricBayes.PolyaTree.PathConvergence
public import NonparametricBayes.Divergence.VariationDensity

/-! # Binary prefix masses and total variation
GV (2017), Theorem 7.16, pp. 175–176. The reference is
uniform on binary paths. No KL hypothesis is imposed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

def binaryCell (l : List Bool) := {x : ℕ → Bool | pathNode x l.length = l}

def binaryMass (P : Measure (ℕ → Bool)) (l : List Bool) := P.real (binaryCell l)

theorem binaryCell_eq_pathCell (x : ℕ → Bool) (n : ℕ) : binaryCell (pathNode x n) =
    pathCell x n := by
  ext y
  simp only [binaryCell,length_pathNode_eq,pathCell_iff,mem_ofPred_eq]

theorem measurableSet_binaryCell (l : List Bool) : MeasurableSet (binaryCell l) := by
  by_cases h : (binaryCell l).Nonempty
  · obtain ⟨x,hx⟩ := h
    have he := binaryCell_eq_pathCell x l.length
    rw [show pathNode x l.length = l from hx] at he
    rw [he]
    exact measurableSet_pathCell _ _
  rw [not_nonempty_iff_eq_empty.mp h]
  exact .empty

theorem binaryCell_cons (b : Bool) (l : List Bool) :
    binaryCell (b::l) = binaryCell l ∩ {x | x l.length = b} := by
  ext x
  simp only [binaryCell,List.length_cons,pathNode,List.cons.injEq,mem_inter_iff,mem_ofPred_eq,and_comm]

theorem binaryCell_nonempty (l : List Bool) : (binaryCell l).Nonempty := by
  induction l with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons b l ih =>
    obtain ⟨x,hx⟩ := ih
    let y := Function.update x l.length b
    have hy : y ∈ pathCell x l.length := fun i hi => Function.update_of_ne (ne_of_lt hi) _ _
    rw [binaryCell_cons]
    exact ⟨y,((pathCell_iff x y l.length).mp hy).trans hx,Function.update_self _ _ _⟩

theorem binaryCell_partition (l : List Bool) :
    Disjoint (binaryCell (false::l)) (binaryCell (true::l)) ∧
    binaryCell (false::l) ∪ binaryCell (true::l) = binaryCell l := by
  rw [binaryCell_cons,binaryCell_cons]
  constructor
  · exact disjoint_left.mpr fun x hx hy => Bool.false_ne_true (hx.2.symm.trans hy.2)
  ext x
  cases h : x l.length <;> simp [h]

def binaryTransition (P : Measure (ℕ → Bool)) (l : List Bool) :=
  binaryMass P (false::l) / binaryMass P l

variable {P Q : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem binaryFlow_binaryMass (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] :
    BinaryFlow (binaryMass P) (binaryTransition P) := by
  refine ⟨?_,?_⟩
  · simp [binaryMass,binaryCell,pathNode]
  intro l
  have he : binaryMass P (false::l) + binaryMass P (true::l) = binaryMass P l := by
    obtain ⟨hd,hu⟩ := binaryCell_partition l
    unfold binaryMass
    rw [← measureReal_union hd (measurableSet_binaryCell _),hu]
  have h0 : 0 ≤ binaryMass P (false::l) := measureReal_nonneg
  have h1 : 0 ≤ binaryMass P (true::l) := measureReal_nonneg
  have hp : 0 ≤ binaryMass P l := measureReal_nonneg
  by_cases hz : binaryMass P l = 0
  · have h0' : binaryMass P (false::l) = 0 := by linarith
    have h1' : binaryMass P (true::l) = 0 := by linarith
    simp [binaryTransition,hz,h0',h1']
  have ht : 0 < binaryMass P l := lt_of_le_of_ne hp (Ne.symm hz)
  unfold binaryTransition
  refine ⟨hp,⟨div_nonneg h0 hp,(div_le_iff₀ ht).mpr (by linarith)⟩,?_,?_⟩
  · rw [mul_div_cancel₀ _ hz]
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hz]
  linarith

theorem lintegral_eq_sum_binaryLevel (P : Measure (ℕ → Bool))
    (f : List Bool → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, f (pathNode x n) ∂P) =
      ∑ l ∈ binaryLevel n, f l * P (binaryCell l) := by
  classical
  let g := fun l => (binaryCell l).indicator (fun _ => f l)
  have hm (l) : Measurable (g l) := measurable_const.indicator (measurableSet_binaryCell l)
  have he (x) : f (pathNode x n) = ∑ l ∈ binaryLevel n, g l x := by
    rw [Finset.sum_eq_single_of_mem (pathNode x n)
        (mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq x n))]
    · exact (indicator_of_mem (show x ∈ binaryCell (pathNode x n) by
        rw [binaryCell_eq_pathCell];exact fun _ _ => rfl) (fun _ => f (pathNode x n))).symm
    intro l hl hn
    refine indicator_of_notMem ?_ _
    change pathNode x l.length ≠ l
    rw [mem_binaryLevel_iff_length_eq.mp hl]
    exact Ne.symm hn
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold g
  rw [lintegral_indicator (measurableSet_binaryCell _),setLIntegral_const]

end NonparametricBayes

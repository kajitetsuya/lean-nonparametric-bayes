/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitDeviation
public import NonparametricBayes.PolyaTree.TreeConsistency

/-! # A finite-sample concentration inequality at one binary node
Castillo (2017), Theorem 1, p. 2078, and (20), pp. 2084–2085.
The scale uses expected visits plus the two prior shapes. The
center retains the deterministic shrinkage bias.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace NonparametricBayes
variable {n : ℕ} {a : ℕ → ℝ≥0}

def expectedShape (a : ℕ → ℝ≥0) (n : ℕ) (P : Measure (ℕ → Bool)) (l : List Bool) : ℝ :=
  2*(a l.length:ℝ)+n*binaryMass P l

def shrinkSplit (a : ℕ → ℝ≥0) (n : ℕ) (P : Measure (ℕ → Bool)) (l : List Bool) : ℝ :=
  ((a l.length:ℝ)+n*binaryMass P (false::l))/expectedShape a n P l

def averagedTree (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0) (n : ℕ) :=
  updatedTree (symmetricShapes a) n ∘ₘ sampleLaw P n

theorem isProbabilityMeasure_averagedTree (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (a : ℕ → ℝ≥0) (n : ℕ) : IsProbabilityMeasure (averagedTree P a n) := by
  unfold averagedTree
  infer_instance

theorem measureReal_updatedTree_le_exp (ha : ∀ j, 0 < a j) (y : TreeData n)
    (l : List Bool) {t : ℝ} (ht : 0 < t) :
    (updatedTree (symmetricShapes a) n y).real
      {z | t < |z l false-((a l.length:ℝ)+visits y (false::l))/(2*(a l.length:ℝ)+visits y l)|} ≤
      4*exp (-((2*(a l.length:ℝ)+visits y l)*t^2)/128) := by
  let b := updatedSplit a y l
  have hb : 0 < ∑ i, b i := by
    have he : 0 < (a l.length:ℝ) := by exact_mod_cast ha _
    have hv : 0 < ((∑ i, b i : ℝ≥0):ℝ) := by
      rw [show ((∑ i, b i : ℝ≥0):ℝ) = _ from updatedSplit_total_eq a y l]
      linarith [visits_nonneg y l]
    exact_mod_cast hv
  have hx := measureReal_dirichletLaw_le_exp b false hb ht
  have he : ((∑ i, b i : ℝ≥0):ℝ) = 2*(a l.length:ℝ)+visits y l :=
    updatedSplit_total_eq a y l
  have hi : (b false:ℝ) = (a l.length:ℝ)+visits y (false::l) := by
    simp only [b,updatedSplit,NNReal.coe_add,NNReal.coe_natCast,count_routedLabels_eq_visits]
  rw [he,hi,neg_mul] at hx
  let S := {p : Bool → ℝ | t < |p false-((a l.length:ℝ)+visits y (false::l))/
      (2*(a l.length:ℝ)+visits y l)|}
  have hs : MeasurableSet S :=
    measurableSet_lt measurable_const (by fun_prop)
  change (updatedTree (symmetricShapes a) n y).real ((fun u => u l) ⁻¹' S) ≤ _
  rw [measureReal_def,← Measure.map_apply (measurable_pi_apply l) hs,updatedTree_apply,
    treePrior,Measure.infinitePi_map_eval]
  exact hx

theorem measureReal_averagedTree_le_exp (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (n : ℕ) (ha : ∀ j, 0 < a j) (l : List Bool) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (averagedTree P a n).real {z | 2*t < |z l false-shrinkSplit a n P l|} ≤
      8*exp (-(expectedShape a n P l*t^2)/256) := by
  have hp : 0 < (a l.length:ℝ) := by exact_mod_cast ha _
  have hs : binaryCell (false::l) ⊆ binaryCell l := by
    rw [binaryCell_cons]
    exact inter_subset_left
  exact split_ratio_tail_le (P := P) (n := n) (measurableSet_binaryCell l)
    (measurableSet_binaryCell _) hs (updatedTree (symmetricShapes a) n)
    (f := fun z => z l false) (by fun_prop)
    (a := (a l.length:ℝ)) (b := 2*(a l.length:ℝ)) (A := expectedShape a n P l)
    rfl (by positivity) ⟨hp.le,by linarith⟩ ht hu fun y => measureReal_updatedTree_le_exp ha y l ht

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitCenter
public import NonparametricBayes.PolyaTree.MeanTreeRisk

/-! # A common simultaneous event for posterior draws and split means
Castillo (2017), Theorems 2–3, pp. 2079–2081. Bounds hold
at all levels without an assumption matching prior regularity
to the true smoothness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0} {n : ℕ}

def branchRadius (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0) (n : ℕ) (H : ℝ)
    (l : List Bool) :=
  H*√((l.length+1:ℝ)/expectedShape a n P l)

def CenteredSplits (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0) (n : ℕ) (H : ℝ)
    (u : List Bool → ℝ) : Prop :=
  ∀ l, |u l-shrinkSplit a n P l| ≤ 2*branchRadius P a n H l

omit [IsProbabilityMeasure P] in
theorem expectedShape_pos (ha : ∀ j, 0 < a j) (n : ℕ) (P : Measure (ℕ → Bool)) (l : List Bool) :
    0 < expectedShape a n P l := by
  have hi : 0 < (a l.length:ℝ) := by exact_mod_cast ha _
  exact add_pos_of_pos_of_nonneg (by positivity : 0 < 2*(a l.length:ℝ))
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)

theorem shrinkSplit_mem_Icc_zero (ha : ∀ j, 0 < a j) (n : ℕ) (l : List Bool) :
    shrinkSplit a n P l ∈ Icc (0:ℝ) 1 := by
  have hp := expectedShape_pos ha n P l
  have he : binaryMass P (false::l) ≤ binaryMass P l :=
    measureReal_mono (by rw [binaryCell_cons];exact inter_subset_left)
  have hi : 0 ≤ binaryMass P (false::l) := measureReal_nonneg
  refine ⟨div_nonneg (by positivity) hp.le,(div_le_one hp).mpr ?_⟩
  unfold expectedShape
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n),(a l.length).coe_nonneg]

theorem centeredSplits_le {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    [IsProbabilityMeasure Q] (u : Y → List Bool → ℝ)
    (ha : ∀ j, 0 < a j) (hu : ∀ᵐ y ∂Q, ∀ l, u y l ∈ Icc (0:ℝ) 1)
    (h : ∀ l : List Bool, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Q.real {y | 2*t < |u y l-shrinkSplit a n P l|} ≤
        8*exp (-(expectedShape a n P l*t^2)/256))
    {H : ℝ} (hh : 0 < H) (hd : 2*exp (-(H^2/256)) ≤ 1/2) :
    Q {y | ¬ CenteredSplits P a n H (u y)} ≤ ENNReal.ofReal (16*exp (-(H^2/256))) := by
  let S := fun l : List Bool => {y | 2*branchRadius P a n H l < |u y l-shrinkSplit a n P l|}
  have he : {y | ¬ CenteredSplits P a n H (u y)} ⊆ ⋃ l, S l := by
    intro y hy
    obtain ⟨l,hl⟩ := not_forall.mp hy
    exact mem_iUnion.mpr ⟨l,lt_of_not_ge hl⟩
  refine (measure_mono he).trans (tree_union_le S hd ?_)
  intro l
  let t := branchRadius P a n H l
  have hp := expectedShape_pos ha n P l
  have ht : 0 < t := by unfold t branchRadius;positivity
  by_cases hb : t ≤ 1
  · rw [← ofReal_measureReal (measure_ne_top Q (S l))]
    apply ENNReal.ofReal_le_ofReal
    refine (h l t ht hb).trans_eq ?_
    have he' : -(expectedShape a n P l*t^2)/256 = -(H^2/256)*(l.length+1:ℝ) := by
      unfold t branchRadius
      rw [mul_pow,sq_sqrt (by positivity)]
      field_simp
    rw [he']
  have hz : ∀ᵐ y ∂Q, y ∉ S l := by
    filter_upwards [hu] with y hy
    obtain ⟨h₁,h₂⟩ := hy l
    obtain ⟨h₃,h₄⟩ := shrinkSplit_mem_Icc_zero (P := P) ha n l
    change ¬ 2*t < |u y l-shrinkSplit a n P l|
    exact not_lt_of_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact le_trans (measure_mono_ae (t := ∅) (hz.mono fun _ h x => (h x).elim)) (by simp)

theorem measure_averagedTree_le (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hp : P ≪ uniformPaths Bool) (n : ℕ)
    {H : ℝ} (hh : 0 < H) (hd : 2*exp (-(H^2/256)) ≤ 1/2) :
    averagedTree P a n {u | ¬ CenteredSplits P a n H (fun l => u l false)} ≤
      ENNReal.ofReal (16*exp (-(H^2/256))) := by
  have hi := isProbabilityMeasure_averagedTree P a n
  refine centeredSplits_le (fun (u : SplitArray) l => u l false) ha ?_
    (fun l _ => measureReal_averagedTree_le_exp P n ha l) hh hd
  filter_upwards [(absolutelyContinuous_averagedTree ha hs hp n).ae_le (ae_binaryFlow_tree ha)]
      with u h
  exact fun l => (h.2 l).2.1

theorem sample_centered_splits_le (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (n : ℕ) (ha : ∀ j, 0 < a j)
    {H : ℝ} (hh : 0 < H) (hd : 2*exp (-(H^2/256)) ≤ 1/2) :
    sampleLaw P n {y | ¬ CenteredSplits P a n H (posteriorSplit a y)} ≤
      ENNReal.ofReal (16*exp (-(H^2/256))) :=
  centeredSplits_le (posteriorSplit a) ha
    (ae_of_all _ fun y l => ((binaryFlow_meanPosteriorLaw ha y).2 l).2.1)
    (fun l _ => split_center_deviation_le P n ha l) hh hd

end NonparametricBayes

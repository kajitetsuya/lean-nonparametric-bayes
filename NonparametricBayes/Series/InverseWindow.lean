/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.InverseScale

/-! # Uniform calibration for diagonal experiments
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. A nonzero multiplier on each
coordinate is needed for recovery. The scalar likelihood itself
and the high frequency estimate allow zero sensitivities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
variable {I : Type*} {k κ g : I → ℝ} {s : ℕ → I → ℝ} {H : Measure ℝ}
    {β ν c C D M p : ℝ}

/-- The multipliers `κ i` are bounded above and below by constants times `k i ^ (-ν)`. -/
def Diagonal (k κ : I → ℝ) (ν c C : ℝ) : Prop :=
  (0 < c ∧ 0 < C) ∧ ∀ i, c*k i^(-ν) ≤ |κ i| ∧ |κ i| ≤ C*k i^(-ν)

/-- The signal multiplier `√n * κ i` for unit noise. -/
def sensitivity (κ : I → ℝ) (n : ℕ) (i : I) := √(n:ℝ)*κ i

theorem Diagonal.abs_sensitivity_le_sqrt_mul (op : Diagonal k κ ν c C) (hk : ∀ i, 1 ≤ k i)
    (hv : 0 ≤ ν)
    (n : ℕ) (i : I) : |sensitivity κ n i| ≤ √(n:ℝ)*C := by
  rw [sensitivity,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (op.2 i).2.trans (mul_le_of_le_one_right op.1.2.le
    (rpow_le_one_of_one_le_of_nonpos (hk i) (neg_nonpos.mpr hv)))

theorem Diagonal.sensitivity_ne_zero (op : Diagonal k κ ν c C) (hk : ∀ i, 1 ≤ k i)
    {n : ℕ} (hn : 0 < n) (i : I) : sensitivity κ n i ≠ 0 := by
  have hp := zero_lt_one.trans_le (hk i)
  have hc := op.1.1
  exact mul_ne_zero (by positivity) (abs_pos.mp ((by positivity : 0 < c*k i^(-ν)).trans_le (op.2 i).1))

theorem resolves_head (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p)
    (op : Diagonal k κ ν c C) (hv : 0 ≤ ν) (hk : ∀ i, 1 ≤ k i)
    (hs : Fits k s β) (hg : ∀ i, |g i| ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ i, k i ≤ n →
      Resolves H (sensitivity κ n i) (s n i) (g i)
        (noiseLevel n (k i)) (headRadius p (log n)) (2*log n) := by
  obtain ⟨L,hl,he⟩ := hs.1
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [he,resolves_low (G := M) hf hd hp hl,ht.eventually (eventually_ge_atTop C)]
    with n hn hr hu
  intro i hi
  refine hr _ _ _ _ (hk i) hi (hg i) (hn i hi).1 ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hn i hi).2).trans
    ((op.abs_sensitivity_le_sqrt_mul hk hv n i).trans ?_)
  exact (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))

theorem eventually_calibrated_tail_le (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal k κ ν c C)
    (hs : Fits k s β) :
    ∀ᶠ n : ℕ in atTop, ∀ i, effective β ν n ≤ k i →
      |s n i| ≤ k i ^ (-(1/2+β)) ∧ |sensitivity κ n i*s n i| ≤ C := by
  obtain ⟨B,hs'⟩ := hs.2
  filter_upwards [(tendsto_effective hb hv).eventually (eventually_ge_atTop B),
    eventually_gt_atTop (0:ℕ)] with n hn h
  intro i hi
  have hu := hs' n i (hn.trans hi)
  have hx : 0 < k i := lt_of_lt_of_le (by unfold effective;positivity) hi
  refine ⟨hu,?_⟩
  rw [sensitivity,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (op.2 i).2 (sqrt_nonneg _)) hu
    (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (mul_nonneg op.1.2.le (by positivity)))).trans ?_
  rw [mul_left_comm, mul_assoc C]
  exact mul_le_of_le_one_right op.1.2.le (effective_high_le hb hv (by positivity) hi)

end NonparametricBayes.HeavyTailedSeries

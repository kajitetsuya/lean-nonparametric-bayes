/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakPrices
public import NonparametricBayes.Mixture.PowerLogRate

/-! # The logarithmic resolution cutoff and its exact loss scale
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. The effective sample size is n
divided by the log inflation. The squared rate is the variance
at the balancing frequency, without another loss in the logarithm.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def adjustedSize (d : ℝ) (n : ℕ) := (n:ℝ)/(log n)^d

def logDimension (β d : ℝ) (n : ℕ) := effective β 0 (adjustedSize d n)

def sharpRate (β d : ℝ) (n : ℕ) :=
  ((log n)^d/(n:ℝ))^(2*β/(2*β+1))

theorem eventually_log_power_le (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, (log n)^d ≤ √(n:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop d (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  filter_upwards [(h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n he hn
  rw [sqrt_eq_rpow]
  exact (div_le_one (by positivity)).mp (le_of_lt he)

theorem eventually_adjusted_bounds {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, √(n:ℝ) ≤ adjustedSize d n ∧ adjustedSize d n ≤ n := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1),eventually_log_power_le d,
    eventually_gt_atTop (0:ℕ)] with n hl hu hn
  have hl' : 1 ≤ log n := hl
  have hp := one_le_rpow hl' hd.le
  unfold adjustedSize
  refine ⟨(le_div_iff₀ (zero_lt_one.trans_le hp)).mpr ?_,
    div_le_self (by positivity) hp⟩
  exact (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))

theorem tendsto_logDimension {β d : ℝ} (hb : 0 < β) (hd : 0 < d) :
    Tendsto (logDimension β d) atTop atTop := by
  have h := tendsto_atTop_mono' atTop ((eventually_adjusted_bounds hd).mono fun _ h => h.1)
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact (tendsto_rpow_atTop (by positivity : 0 < 1/(2*β+2*0+1))).comp h

theorem logDimension_bounds {β d : ℝ} (hb : 0 < β) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ logDimension β d n ∧ logDimension β d n ≤ n ∧
      (n:ℝ) ≤ logDimension β d n ^ (2*(2*β+1)) := by
  filter_upwards [eventually_adjusted_bounds hd,eventually_gt_atTop (0:ℕ)] with n he hn
  have hl : 1 ≤ adjustedSize d n := le_trans
    (by simpa using sqrt_le_sqrt (by exact_mod_cast show 1 ≤ n from hn : 1 ≤ (n:ℝ))) he.1
  obtain ⟨h₁,h₂⟩ := effective_bounds hb (le_refl 0) hl
  refine ⟨h₁,h₂.trans he.2,?_⟩
  have hp : 0 < adjustedSize d n := zero_lt_one.trans_le hl
  have hx : 0 < 2*β+1 := by positivity
  rw [logDimension,effective,← rpow_mul hp.le,
    show 1/(2*β+2*0+1)*(2*(2*β+1)) = 2 by ring_nf;field_simp;ring,rpow_two]
  exact (sq_sqrt (by positivity : 0 ≤ (n:ℝ))).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) he.1 _)

theorem sharpRate_eq {β d : ℝ} {n : ℕ} (hn : 0 < n) (hl : 0 < log n) :
    sharpRate β d n = logDimension β d n ^ (-(2*β)) := by
  have hp : 0 < adjustedSize d n := by unfold adjustedSize; positivity
  rw [sharpRate,show (log n)^d/(n:ℝ) = (adjustedSize d n)⁻¹ by rw [adjustedSize,inv_div],
    inv_rpow hp.le,← rpow_neg hp.le,logDimension,effective,← rpow_mul hp.le]
  congr 1
  ring

theorem logDimension_eq_sharpRate {β d : ℝ} (hb : 0 < β) {n : ℕ} (hn : 0 < n) (hl : 0 < log n) :
    logDimension β d n * ((log n)^d/(n:ℝ)) = sharpRate β d n := by
  have hp : 0 < adjustedSize d n := by unfold adjustedSize;positivity
  have hx : 0 < 2*β+1 := by positivity
  rw [sharpRate_eq hn hl,logDimension,effective,← rpow_mul hp.le,
    show (log n)^d/(n:ℝ) = (adjustedSize d n)^(-1:ℝ) by rw [rpow_neg_one,adjustedSize,inv_div],
    ← rpow_add hp,mul_zero,add_zero]
  congr 1
  field_simp
  ring

end NonparametricBayes.HeavyTailedSeries

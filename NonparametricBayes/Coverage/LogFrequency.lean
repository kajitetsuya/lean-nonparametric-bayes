/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpectralPrior

/-! # A square-summable envelope at the lower endpoint
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6. This envelope requires only a bounded forward multiplier. No positive degree of ill-posedness is necessary.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries

def logAmplitude (k : Seq) (n : ℝ) (i : ℕ) :=
  (1+log (freq i))*(n*k i^2/freq i)

theorem log_frequency_le {x : ℝ} (hx : 1 ≤ x) :
    (1+log x)/x ≤ 4*x^(-(3/4):ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hh := log_le_sub_one_of_pos (show 0 < x^(1/4:ℝ) by positivity)
  rw [log_rpow hp] at hh
  rw [div_le_iff₀ hp,mul_assoc,← rpow_add_one hp.ne',
    show -(3/4:ℝ)+1=1/4 by norm_num]
  linarith

theorem summable_sq_logAmplitude {k : Seq} {B : ℝ} (hk : ∀ i, k i^2 ≤ B) {n : ℝ} (hn : 0 < n) :
    Summable (fun i => (logAmplitude k n i)^2) := by
  have ht := (summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)
  have hu : Summable (fun i => freq i ^ (-(3/2):ℝ)) := by simpa [freq,Function.comp_def] using ht
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hu.mul_left ((n*B*4)^2))
  have hx := freq_ge i
  have hp := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  have he : logAmplitude k n i ≤ n*B*4*(freq i)^(-(3/4):ℝ) := by
    rw [logAmplitude,show (1+log (freq i))*(n*k i^2/freq i) =
      n*k i^2*((1+log (freq i))/freq i) by ring,mul_assoc (n*B)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk i) hn.le) (log_frequency_le hx)
      (by positivity) (mul_nonneg hn.le ((sq_nonneg _).trans (hk i)))
  have h := pow_le_pow_left₀ (by unfold logAmplitude;positivity) he 2
  rw [mul_pow,← rpow_mul_natCast hp.le,show (-(3/4):ℝ)*(↑(2:ℕ):ℝ)= -(3/2) by norm_num] at h
  exact h

theorem summable_sq_sqrt_mul {k t : Seq} {B : ℝ} (hk : ∀ i, k i^2 ≤ B) (n : ℝ)
    (ht : Summable fun i => t i^2) :
    Summable fun i => (√n*k i*t i)^2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (ht.mul_left ((√n)^2*B))
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg _)) (sq_nonneg _)

end NonparametricBayes.AdaptiveCredibleBall

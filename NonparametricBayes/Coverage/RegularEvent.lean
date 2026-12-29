/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LogFrequency
public import NonparametricBayes.Coverage.ShiftedSeries
public import NonparametricBayes.Coverage.PairedSeries

/-! # A common event for the complete likelihood series
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.1)–(2.7), pp. 5–6. Only boundedness of the forward coefficients and finite energy of the truth are used.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
variable {k t : Seq} {n : ℝ}

def signal (k t : Seq) (n : ℝ) (i : ℕ) := √n*k i*t i

def readings (k t : Seq) (n : ℝ) (z : Seq) (i : ℕ) :=
  k i*t i + (√n)⁻¹*z i

theorem measurePreserving_readings (k t : Seq) (hn : 0 < n) :
    MeasurePreserving (readings k t n) (standard ℕ) (experiment k (noise n) t) := by
  have he : (fun _ : ℕ => squared ((√n)⁻¹)) = noise n := by
    funext i
    apply NNReal.eq
    change ((√n)⁻¹)^2 = (noise n i:ℝ)
    rw [noise_coe hn,inv_pow,sq_sqrt hn.le]
  rw [experiment_apply,← he]
  exact measurePreserving_affine _ _

theorem sq_readings_eq (k t z : Seq) (hn : 0 < n) (i : ℕ) :
    n*(readings k t n z i)^2 = (z i + signal k t n i)^2 := by
  have he : √n*readings k t n z i = z i + signal k t n i := by
    rw [readings,signal,mul_add,mul_inv_cancel_left₀ (by positivity)]
    ring
  rw [← he,mul_pow,sq_sqrt hn.le]

theorem ae_regularData_readings {B : ℝ} (hk : ∀ i, k i^2 ≤ B) (hn : 0 < n)
    (ht : Summable fun i => t i^2) :
    ∀ᵐ z ∂standard ℕ, regularData k n (readings k t n z) := by
  have hu : Summable fun i => signal k t n i^2 := summable_sq_sqrt_mul hk n ht
  have hh := summable_sq_logAmplitude hk hn
  let A := fun i => amplitude k n i/2
  let B' := fun i => -(log (freq i)*amplitude k n i)
  have hl (i) : 0 ≤ amplitude k n i := by
    have hi := zero_lt_one.trans_le (freq_ge i)
    unfold amplitude
    positivity
  have hx (i) : logAmplitude k n i = (1+log (freq i))*amplitude k n i := rfl
  have hA : Summable fun i => A i^2 := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hh
    unfold A
    rw [hx]
    exact pow_le_pow_left₀ (by have := hl i;positivity) (by
      nlinarith [hl i,log_nonneg (freq_ge i)]) _
  have hB : Summable fun i => B' i^2 := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hh
    unfold B'
    rw [neg_sq,hx]
    exact pow_le_pow_left₀ (mul_nonneg (log_nonneg (freq_ge i)) (hl i))
      (by linarith [hl i]) _
  filter_upwards
      [ae_exists_sumsTo_sq_add_sub_one hA hu,ae_exists_sumsTo_sq_add_sub_one hB hu,
        ae_summable_sq_mul_one hh hu] with z ha hb hz
  have he : baseline k n (readings k t n z) = fun i => A i*((z i+signal k t n i)^2-1) := by
    funext i
    rw [baseline,sq_readings_eq _ _ _ hn]
    unfold A;ring
  have hf : tangent k n (readings k t n z) = fun i => B' i*((z i+signal k t n i)^2-1) := by
    funext i
    rw [tangent,sq_readings_eq _ _ _ hn]
    unfold B';ring
  rw [regularData,he,hf]
  refine ⟨?_,ha,hb⟩
  refine Summable.of_nonneg_of_le (fun i => by
    have := log_nonneg (freq_ge i);unfold scoreCost;positivity) (fun i => ?_) hz
  rw [scoreCost,sq_readings_eq _ _ _ hn,hx,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith [log_nonneg (freq_ge i)]) (sq_nonneg _)) (by positivity)

end NonparametricBayes.AdaptiveCredibleBall

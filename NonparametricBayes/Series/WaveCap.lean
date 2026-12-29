/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveSupport

/-! # High frequency coordinate thresholds in the wavelet model
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10, and pp. 29–33. The excess power
β/2 leaves a summable margin even at the threshold α = β + 1/q.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

def cap (β L x k : ℝ) := L^3 * (k/x)^(β/2) * k^(-(1/2+β))

variable {x k L β q M n s : ℝ}

theorem cap_pos (hl : 0 < L) (hx : 0 < x) (hk : 0 < k) (β : ℝ) : 0 < cap β L x k :=
  by unfold cap;positivity

theorem sqrt_mul_cap_eq (hx : 0 < x) (hk : 0 < k) (β L : ℝ) :
    √k * cap β L x k = L^3*x^(-β)*(k/x)^(-(β/2)) := by
  rw [cap,sqrt_eq_rpow]
  calc
    _ = L^3 * (k/x)^(β/2) * k^(-β) := by
      rw [mul_left_comm,← rpow_add hk,show 1/2 + -(1/2+β) = -β by ring]
    _ = L^3 * (k/x)^(β/2) * ((k/x)^(-β)*x^(-β)) := by
      rw [← mul_rpow (by positivity) hx.le,div_mul_cancel₀ _ hx.ne']
    _ = _ := by
      rw [← mul_assoc, mul_assoc (L^3),← rpow_add (by positivity),
        show β/2 + -β = -(β/2) by ring]
      ring

theorem sq_noiseLevel_le_cap (hb : 0 < β) (hx : 0 < x) (hu : x ≤ n)
    (hl : 1 ≤ log n) (he : 1 ≤ k) (hk : x ≤ k) {g : ℝ} (hg : |g| ≤ M*k^(-(1/2+β)))
    (hc : 4*(2+(β/4)⁻¹)^2*M ≤ log n) :
    4*noiseLevel n k ^ 2*|g| ≤ cap β (log n) x k := by
  have hp := hx.trans_le hk
  have hn : 0 ≤ log n := by linarith
  have ha : 0 ≤ noiseLevel n k := add_nonneg hn (log_nonneg he)
  have ht := pow_le_pow_left₀ ha (high_noise_le hl hx hu hk (by positivity : 0 < β/4)) 2
  rw [mul_pow,← rpow_mul_natCast (by positivity),show β/4*((2:ℕ):ℝ) = β/2 by push_cast;ring] at ht
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
    hg (abs_nonneg _) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (log n)^2*(k/x)^(β/2)*k^(-(1/2+β)))
  unfold cap
  linarith

theorem abs_div_cap_le (hq : 1 ≤ q) (hb : 0 < β) (hl : 1 ≤ L)
    (hx : 0 < x) (hk : x ≤ k) {z : ℝ} (hz : 1 ≤ z) (hu : z ≤ k/x)
    (hs : |s| ≤ k^(-(1/2+(β+1/q)))) :
    (|s|/cap β L x k)^q ≤ (L^3)⁻¹*z^(-(β/2))*k⁻¹ := by
  have hp := hx.trans_le hk
  have hq' : 0 < q := by linarith
  have hl' : 0 < L := by linarith
  have hz' : 0 < z := by linarith
  have h₁ : |s|/cap β L x k ≤ (L^3)⁻¹*z^(-(β/2))*k^(-(1/q)) := by
    rw [div_le_iff₀ (cap_pos hl' hx hp _)]
    refine hs.trans ?_
    rw [show -(1/2+(β+1/q)) = -(1/q)+ -(1/2+β) by ring,rpow_add hp,cap,rpow_neg hz'.le]
    have ht := rpow_le_rpow hz'.le hu (by positivity : 0 ≤ β/2)
    field_simp
    exact ht
  refine (rpow_le_rpow (by unfold cap;positivity) h₁ hq'.le).trans ?_
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul hp.le,
    show -(1/q)*q = -1 by field_simp,rpow_neg_one]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have he : (L^3)⁻¹*z^(-(β/2)) ≤ 1 := (mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hz (by linarith))).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
  simpa using rpow_le_rpow_of_exponent_ge (by positivity) he hq

end NonparametricBayes.HeavyTailedSeries

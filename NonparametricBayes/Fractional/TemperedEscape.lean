/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerBlock

/-! # Posterior overshrinkage throughout the transition band
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 2, PDF p. 7. The upper bound on coordinate escape
is uniform in the fractional power, including the ordinary update.
The likelihood envelope is applied only on the restricted noise event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_scalar
    isMarkovKernel_observe

def escapeFactor (p : ℝ) :=
  2 + (HeavyTailedSeries.reserve (law p) 1)⁻¹ * ENNReal.ofReal ((2:ℝ)^(1/p))

theorem escapeFactor_ne_top {p : ℝ} (hp : 0 < p) : escapeFactor p ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (reserve_pos hp).ne') ENNReal.ofReal_ne_top⟩

variable {ρ p c g t s V : ℝ}

theorem lintegral_observe_le_escapeFactor (hr : 0 < ρ) (hu : ρ ≤ 1) (hp : 0 < p)
    (hc : 0 < c) (hl : c ≤ 1/64) (hv : 0 < V)
    (hs : 0 < s) (ht : |t*s| ≤ 1) (hg : 0 < g)
    (hm : (t*g)^2 ≤ c^2*V) (hz : c/4*V ≤ (g/2/s)^p/(2*p)) :
    let _ := isProbabilityMeasure_law hp
    (∫⁻ y, scalar (scaleLaw (law p) s) ρ t y (exceed (g/2)) ∂observe t g) ≤
      escapeFactor p * e (-(c^2*V)/2) := by
  intro hH
  let a := √(c^2*V)
  let S := good (t*g) a
  let M := scaleLaw (law p) s
  let A := exceed (g/2)
  have he : M A = law p (exceed (g/2/s)) := by
    unfold M A scaleLaw
    rw [Measure.map_apply (by fun_prop) (measurableSet_exceed _)]
    congr 1
    ext z
    change g/2 < |s*z| ↔ g/2/s < |z|
    rw [abs_mul,abs_of_pos hs,div_lt_iff₀ hs,mul_comm]
  have h₀ := measure_law_exceed_le hp (by positivity : 0 ≤ g/2/s)
  have ha : a^2 = c^2*V := sq_sqrt (by positivity)
  have hh : 2*(c^2*V) + -(c/4*V) ≤ -(c^2*V)/2 := by
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : 2*c^2-c/4 ≤ -c^2/2) hv.le]
  let q := (HeavyTailedSeries.reserve (law p) 1)⁻¹ * ENNReal.ofReal ((2:ℝ)^(1/p))
  have hb (y) (hy : y ∈ S) : scalar M ρ t y A ≤ q*e (-(c^2*V)/2) := by
    have h : |y-t*g| ≤ a := hy
    have h₁ : y^2/2 ≤ 2*(c^2*V) := by
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs (y-t*g),sq_nonneg (y-2*(t*g))]
    refine (measure_scalar_le (H := law p) hr hu ht (measurableSet_exceed (g/2)) y).trans ?_
    rw [show scaleLaw (law p) s (exceed (g/2)) = _ from he]
    unfold q
    rw [mul_assoc _ (ENNReal.ofReal ((2:ℝ)^(1/p)))]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl h₀).trans ?_)
    rw [mul_left_comm,← e_add]
    exact mul_le_mul' le_rfl (e_mono (by linarith))
  rw [← lintegral_add_compl _ (measurableSet_good (t*g) a).compl,compl_compl,escapeFactor,add_mul]
  apply add_le_add
  · refine le_trans (b := ∫⁻ _y in Sᶜ, (1:ℝ≥0∞) ∂observe t g)
      (lintegral_mono fun _ => prob_le_one) ?_
    rw [setLIntegral_const,one_mul]
    refine (measure_observe_le_noiseCost t g (by unfold a;positivity : 0 ≤ a)).trans_eq ?_
    rw [noiseCost,ha,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    rfl
  refine le_trans (setLIntegral_mono' (measurableSet_good _ _) hb) ?_
  rw [setLIntegral_const]
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

attribute [local instance] isProbabilityMeasure_polynomialPrior

theorem lintegral_observe_saturated_le_escapeFactor {β α : ℝ} (hb : 0 < β) (ha : β < α) (hp : 0 < p)
    (hu : p ≤ 1)
    (hc : 0 < c) (hl : c ≤ 1/64) (hr : 0 < ρ) (hv : ρ ≤ 1)
    {n : ℕ} (hn : 0 < n) (i) (hi : i ∈ bandIndex (complexity α β p) n) :
    let _ := isProbabilityMeasure_law hp
    let g := saturated β c i
    (∫⁻ y, scalar (polynomialPrior (law p) α i) ρ (√(n:ℝ)) y (exceed (g/2))
      ∂observe (√(n:ℝ)) g) ≤
      escapeFactor p * e (-(c^2*dimension α β p n^(p*(α-β)))/2) := by
  intro hH g
  obtain ⟨hx,hk,_,ht,he⟩ := band_parameters hb ha hp (by linarith) hn i hi
  have hf := zero_lt_one.trans_le (freq_ge i)
  have hx' := zero_lt_one.trans_le hx
  refine lintegral_observe_le_escapeFactor hr hv hp hc hl (by positivity)
    (by unfold powerScale;positivity) ht (by unfold g saturated powerScale;positivity) ?_
    (rpow_le_powerScale ha hp hu hc hl hx hk)
  unfold g saturated
  rw [mul_left_comm,mul_pow]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end NonparametricBayes.TemperedPosterior

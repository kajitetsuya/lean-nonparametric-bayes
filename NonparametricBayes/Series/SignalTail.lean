/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveMoment

/-! # High signal tests without an integrability assumption on coefficients
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorems 1 and 3, PDF pp. 6–7, 11. The comparison outside
a fixed multiple of the true signal works even when its magnitude
exceeds the noise envelope. It only requires a prior tail bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_reverseLaw
    isMarkovKernel_observe

variable {t y g f a s v : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

def overshoot (g v : ℝ) := exceed (8*|g|+v)

theorem measurableSet_overshoot (g v) : MeasurableSet (overshoot g v) := measurableSet_exceed _

theorem overshoot_score_le (hv : 0 ≤ v) (hf : f ∈ overshoot g v) (hy : y ∈ good (t*g) a) :
    score t y f ≤ 2*a^2/3 := by
  change 8*|g|+v < |f| at hf
  change |y-t*g| ≤ a at hy
  have he : 8*|t*g| ≤ |t*f| := by
    rw [abs_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h : |y| ≤ a+|t*g| := by linarith [abs_sub_abs_le_abs_sub y (t*g)]
  have hx := mul_le_mul_of_nonneg_right h (abs_nonneg (t*f))
  have hz := mul_le_mul_of_nonneg_right he (abs_nonneg (t*f))
  unfold score
  nlinarith [le_abs_self (y*(t*f)),abs_mul y (t*f),sq_abs (t*f),sq_nonneg (3*|t*f|-4*a)]

theorem measure_reverseLaw_overshoot_le (hv : 0 ≤ v) (hy : y ∈ good (t*g) a) (ht : |t*s| ≤ 1) :
    reverseLaw (scaleLaw H s) t y (overshoot g v) ≤
      (reserve H 1)⁻¹ * (ENNReal.ofReal (exp (2*a^2/3)) * scaleLaw H s (exceed v)) := by
  rw [reverseLaw,updateKernel_apply,
      weightedUpdate_apply (lintegral_likelihood_mem_Ioo_zero _ _ _) (measurableSet_overshoot _ _),
    ENNReal.div_eq_inv_mul]
  refine mul_le_mul' (ENNReal.inv_le_inv.mpr (reserve_le_lintegral_scaleLaw H ht y)) ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (measure_mono
    (show overshoot g v ⊆ exceed v from fun x hx =>
      lt_of_le_of_lt (le_add_of_nonneg_left (by positivity : 0 ≤ 8*|g|)) hx)))
  rw [← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_overshoot _ _) fun _ hf =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (overshoot_score_le hv hf hy))

/-- The constant `A` is at least one, and `H {x | u < |x|} ≤ A / u` for every `u > 0`. -/
def WeakTail (H : Measure ℝ) (A : ℝ) :=
  1 ≤ A ∧ ∀ u : ℝ, 0 < u → H (exceed u) ≤ ENNReal.ofReal (A/u)

omit [IsProbabilityMeasure H] in
theorem WeakTail.measure_scaleLaw_exceed_le {A : ℝ} (ha : WeakTail H A) (s : ℝ) (hv : 0 < v) :
    scaleLaw H s (exceed v) ≤ ENNReal.ofReal (A*|s|/v) := by
  rw [scaleLaw,Measure.map_apply (by fun_prop) (measurableSet_exceed _)]
  by_cases hh : s = 0
  · have he : (fun z => s*z) ⁻¹' exceed v = ∅ := by
      ext z;simp [hh,exceed,hv.le]
    rw [he,measure_empty];exact bot_le
  have hs := abs_pos.mpr hh
  have he : (fun z => s*z) ⁻¹' exceed v = exceed (v/|s|) := by
    ext z
    change v < |s*z| ↔ v/|s| < |z|
    rw [abs_mul,div_lt_iff₀ hs,mul_comm |s|]
  rw [he]
  refine (ha.2 _ (by positivity)).trans_eq ?_
  congr 1
  field_simp

end NonparametricBayes.HeavyTailedSeries

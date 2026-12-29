/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoordinateTail

/-! # Sharper expected posterior tail by splitting the likelihood
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF p. 7. Splitting off a small positive power
of the likelihood on a Gaussian noise event weakens the required
price from x to the power −2−3δ to the power −1−2δ.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw isProbabilityMeasure_productPrior
  isMarkovKernel_productUpdate isMarkovKernel_dataLaw

variable {δ x t f g v s A : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem lintegral_observe_le_one {r : ℝ} (hr : 0 ≤ r)
    (hf : 2*|t*g| ≤ (1-r)*|t*f|) :
    (∫⁻ y, ENNReal.ofReal (exp (r*score t y f)) ∂observe t g) ≤ 1 := by
  have he (y) : ENNReal.ofReal (exp (r*score t y f)) =
      ENNReal.ofReal (exp (-(r*(t*f)^2/2))) * ENNReal.ofReal (exp (r*(t*f)*y)) := by
    rw [score,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add];congr 2;ring
  simp_rw [he]
  rw [observe_apply,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normal_mgf_lintegral,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,NNReal.coe_one,
    ENNReal.ofReal_le_one,exp_le_one_iff]
  have hb := mul_le_mul_of_nonneg_right hf (abs_nonneg (t*f))
  rw [mul_assoc,mul_assoc,← sq,sq_abs,← abs_mul] at hb
  have hh : 2*(t*g)*(t*f) ≤ (1-r)*(t*f)^2 := by linarith [le_abs_self (t*g*(t*f))]
  linarith [mul_le_mul_of_nonneg_left hh hr]

theorem power_restricted_le (hd : 0 < δ) (hx : 1 ≤ x) (hf : stretch δ * |g| ≤ |f|) :
    (∫⁻ y in good (t*g) (deviation δ x), likelihood t y f ∂observe t g) ≤
      ENNReal.ofReal (exp (δ*log x)) := by
  let r := 1-δ/(1+2*δ)
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hu : 2*|t*g| ≤ (1-r)*|t*f| := by
    have he : 2*|g| ≤ (1-r)*|f| := by
      rw [stretch,div_mul_eq_mul_div,div_le_iff₀ hd] at hf
      rw [show 1-r = δ/(1+2*δ) by unfold r; ring,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_left he (abs_nonneg t)]
  let F := fun y => ENNReal.ofReal (exp (r*score t y f))
  refine le_trans (b := ∫⁻ y in good (t*g) (deviation δ x), ENNReal.ofReal (exp (δ*log x))*F y
    ∂observe t g) ?_ ?_
  · refine setLIntegral_mono' (measurableSet_good _ _) fun y hy => ?_
    unfold F
    rw [likelihood,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    have he : (1-r)*score t y f ≤ (1-r)*((1+2*δ)*log x) :=
      mul_le_mul_of_nonneg_left (weak_score_le hd hx hy hf)
        (by unfold r;rw [sub_sub_cancel];positivity)
    have hh : (1-r)*((1+2*δ)*log x) = δ*log x := by
      unfold r
      rw [sub_sub_cancel,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ F).trans
    (lintegral_observe_le_one hr hu))).trans_eq (mul_one _)

theorem restricted_charge_le (hd : 0 < δ) (hx : 1 ≤ x) (hv : 0 < v)
    (ht : |t*s| ≤ 1) (g : ℝ) :
    (∫⁻ y in good (t*g) (deviation δ x),
      reverseLaw (scaleLaw H s) t y (exceed (stretch δ*|g|+v)) ∂observe t g) ≤
      (reserve H 1)⁻¹ * (ENNReal.ofReal (exp (δ*log x))*scaleLaw H s (exceed v)) := by
  let S := exceed (stretch δ*|g|+v)
  let B := good (t*g) (deviation δ x)
  let M := scaleLaw H s
  refine le_trans (b := ∫⁻ y in B, (reserve H 1)⁻¹ * (∫⁻ f in S, likelihood t y f ∂M)
    ∂observe t g) (lintegral_mono fun y => ?_) ?_
  · rw [reverseLaw,updateKernel_apply,
      weightedUpdate_apply (lintegral_likelihood_mem_Ioo_zero _ _ _) (measurableSet_exceed _),
      ENNReal.div_eq_inv_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (reserve_le_lintegral_scaleLaw H ht y)) le_rfl
  have hi : Measurable fun y => ∫⁻ f in S, likelihood t y f ∂M :=
    (likelihood_measurable t).lintegral_prod_right
  rw [lintegral_const_mul _ hi,lintegral_lintegral_swap (likelihood_measurable t).aemeasurable]
  have he : S ⊆ exceed v := fun z hz => lt_of_le_of_lt
    (le_add_of_nonneg_left (by unfold stretch; positivity : 0 ≤ stretch δ*|g|)) hz
  refine mul_le_mul' le_rfl (le_trans ?_ (mul_le_mul' le_rfl (measure_mono he)))
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_exceed _) fun f hf => power_restricted_le hd hx ?_
  exact le_trans (le_add_of_nonneg_right hv.le) (le_of_lt hf)

end NonparametricBayes.HeavyTailedSeries

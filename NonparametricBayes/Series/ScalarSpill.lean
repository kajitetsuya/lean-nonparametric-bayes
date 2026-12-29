/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ScalarSequence

/-! # Truncated likelihood moments outside a signal-dependent interval
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10, proofs pp. 19–22, 28–31.
A coordinate with small standardized signal uses the exact first
moment. Otherwise the likelihood is bounded by one on the
restricted data event. Neither estimate uses a prior tail index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw

/-- The observations within `a` of `u`. -/
def good (u a : ℝ) := {y : ℝ | |y-u| ≤ a}

theorem measurableSet_good (u a : ℝ) : MeasurableSet (good u a) :=
  measurableSet_le (by fun_prop) measurable_const

variable {t f g y a : ℝ}

theorem score_nonpos (h : 2*|y| ≤ |t*f|) : score t y f ≤ 0 := by
  unfold score
  have he := mul_le_mul_of_nonneg_right h (abs_nonneg (t*f))
  nlinarith [sq_abs (t*f),abs_mul y (t*f),le_abs_self (y*(t*f))]

theorem spill_dichotomy (ha : 1 ≤ a) (hf : 4*a^2*|t*g| ≤ |t*f|) :
    (t*f)*(t*g) ≤ 4 ∨ ∀ y ∈ good (t*g) a, 2*|y| ≤ |t*f| := by
  by_cases h : a*|t*g| ≤ 1 ∧ |t*f| ≤ 4*a
  · left
    have he := mul_le_mul_of_nonneg_right h.2 (abs_nonneg (t*g))
    exact (le_abs_self _).trans (by rw [abs_mul];linarith [h.1])
  right
  intro y hy
  have hu : |y| ≤ a+|t*g| := by
    change |y-t*g| ≤ a at hy
    linarith [abs_sub_abs_le_abs_sub y (t*g)]
  by_cases hs : a*|t*g| ≤ 1
  · have hx := lt_of_not_ge fun hl => h ⟨hs,hl⟩
    have hz := le_mul_of_one_le_left (abs_nonneg (t*g)) ha
    linarith
  have h₁ : a ≤ a^2*|t*g| := by
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) (by linarith : 0 ≤ a)]
  have h₂ : |t*g| ≤ a^2*|t*g| :=
    le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)
  linarith

theorem lintegral_restrict_observe_le_ofReal_exp (ha : 1 ≤ a) (hf : 4*a^2*|t*g| ≤ |t*f|) :
    (∫⁻ y in good (t*g) a, likelihood t y f ∂observe t g) ≤ ENNReal.ofReal (exp 4) := by
  rcases spill_dichotomy ha hf with h|h
  · exact (setLIntegral_le_lintegral _ _).trans
      ((lintegral_observe_eq_ofReal_exp t f g).trans_le
        (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)))
  refine le_trans (b := ∫⁻ _y in good (t*g) a, (1:ℝ≥0∞) ∂observe t g) ?_ ?_
  · refine setLIntegral_mono' (measurableSet_good _ _) fun y hy => ?_
    exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (score_nonpos (h y hy)))
  rw [setLIntegral_const,one_mul]
  exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr (by norm_num)))

theorem posterior_spill_le {M : Measure ℝ} [IsProbabilityMeasure M] (ha : 1 ≤ a)
    {G : ℝ → ℝ≥0∞} (hg : Measurable G) (hf : ∀ f, G f ≠ 0 → 4*a^2*|t*g| ≤ |t*f|)
    {d : ℝ≥0∞} (hd : ∀ y ∈ good (t*g) a, d ≤ ∫⁻ f, likelihood t y f ∂M) :
    (∫⁻ y in good (t*g) a, ∫⁻ f, G f ∂reverseLaw M t y ∂observe t g) ≤
      d⁻¹ * (ENNReal.ofReal (exp 4) * ∫⁻ f, G f ∂M) := by
  let F := fun y f => likelihood t y f * G f
  have hm : Measurable (Function.uncurry F) :=
    (likelihood_measurable t).mul (hg.comp measurable_snd)
  refine le_trans (b := ∫⁻ y in good (t*g) a, d⁻¹ * (∫⁻ f, F y f ∂M) ∂observe t g) ?_ ?_
  · refine setLIntegral_mono' (measurableSet_good _ _) fun y hy => ?_
    rw [lintegral_reverseLaw_eq_lintegral_likelihood _ _ _ hg,ENNReal.div_eq_inv_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (hd y hy)) le_rfl
  rw [lintegral_const_mul _ hm.lintegral_prod_right,lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul _ hg]
  refine mul_le_mul' le_rfl (lintegral_mono fun f => ?_)
  unfold F
  rw [lintegral_mul_const _ (show Measurable (fun y => likelihood t y f) by
    unfold likelihood score;fun_prop)]
  by_cases h : G f = 0
  · simp [h]
  exact mul_le_mul' (lintegral_restrict_observe_le_ofReal_exp ha (hf f h)) le_rfl

end NonparametricBayes.HeavyTailedSeries

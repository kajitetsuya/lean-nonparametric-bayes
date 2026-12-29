/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Update
public import NonparametricBayes.GaussianProcess.GaussianRisk

/-! # Normalized penalties on a joint prior
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, equations (3.5)–(3.6) and (4.2), PDF pp. 8–9.
The hyperparameter and the function may be dependent. A single
local event controls both normalization and the posterior witness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

variable {Θ : Type*} [MeasurableSpace Θ] {γ : Measure Θ} [IsProbabilityMeasure γ]
    {c : Θ → ℝ} {W : Set Θ} {t : ℝ}

def weight (c : Θ → ℝ) (θ : Θ) := ENNReal.ofReal (exp (-c θ))
/-- The prior `γ` reweighted by `exp (-c)` and normalized. -/
def priced (γ : Measure Θ) (c : Θ → ℝ) := weightedUpdate γ (weight c) γ

theorem isProbabilityMeasure_priced (γ : Measure Θ) [IsProbabilityMeasure γ] (c : Θ → ℝ) :
    IsProbabilityMeasure (priced γ c) := by unfold priced;infer_instance

omit [IsProbabilityMeasure γ] in
theorem le_local_price (hw : MeasurableSet W)
    {u v : ℝ} (hm : ENNReal.ofReal (exp (-u)) ≤ γ W) (he : ∀ θ ∈ W, c θ ≤ v) :
    ENNReal.ofReal (exp (-(u+v))) ≤ ∫⁻ θ in W, weight c θ ∂γ := by
  rw [neg_add,add_comm,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  refine (mul_le_mul' le_rfl hm).trans ?_
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hw] with θ hθ
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (he θ hθ)))

theorem price_bounds (hc : ∀ θ, 0 ≤ c θ) (hw : MeasurableSet W)
    (hm : ENNReal.ofReal (exp (-t)) ≤ ∫⁻ θ in W, weight c θ ∂γ) :
    ENNReal.ofReal (exp (-t)) ≤ priced γ c W ∧
    ∀ A : Set Θ, MeasurableSet A → (∀ θ ∈ A, 5*t ≤ c θ) →
      priced γ c A ≤ ENNReal.ofReal (exp (-(4*t))) := by
  let Z := ∫⁻ θ, weight c θ ∂γ
  have hz : ENNReal.ofReal (exp (-t)) ≤ Z := hm.trans (setLIntegral_le_lintegral _ _)
  have h1 : Z ≤ 1 := by
    refine le_trans (b := ∫⁻ _θ, (1:ℝ≥0∞) ∂γ) (lintegral_mono fun θ => ?_) (by simp)
    exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hc θ)))
  have hg : Z ∈ Ioo 0 ∞ :=
    ⟨(ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le hz,h1.trans_lt ENNReal.one_lt_top⟩
  constructor
  · rw [priced,weightedUpdate_apply hg hw]
    exact hm.trans ((ENNReal.le_div_iff_mul_le (.inl hg.1.ne') (.inl hg.2.ne)).mpr
      (by simpa only [mul_one] using mul_le_mul' (le_refl _) h1))
  intro A ha he
  rw [priced,weightedUpdate_apply hg ha]
  apply (ENNReal.div_le_iff hg.1.ne' hg.2.ne).mpr
  refine le_trans ?_ (mul_le_mul' le_rfl hz)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show -(4*t)+ -t = -(5*t) by ring]
  refine le_trans (b := ∫⁻ _θ in A, ENNReal.ofReal (exp (-(5*t))) ∂γ) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ha] with θ hθ
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (he θ hθ)))
  rw [setLIntegral_const]
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

end NonparametricBayes.DeepGaussianProcess

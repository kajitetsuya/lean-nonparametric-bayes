/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SequenceTransfer
public import NonparametricBayes.GaussianProcess.GaussianProjection

/-! # One-coordinate posterior with arbitrary real prior
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10.
Standardizing each observation gives unit noise, arbitrary real
sensitivity, and the original parameter as the posterior target.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

def observe (t : ℝ) : Kernel ℝ ℝ :=
  (gaussianObservation 1).comap (fun f => t*f) (by fun_prop)

theorem isMarkovKernel_observe (t : ℝ) : IsMarkovKernel (observe t) := by
  unfold observe;infer_instance

attribute [local instance] isMarkovKernel_observe

theorem observe_apply (t f : ℝ) : observe t f = gaussianReal (t*f) 1 := rfl

/-- The log-likelihood ratio of the coefficient `f` against zero at the observation `y`. -/
def score (t y f : ℝ) := y*(t*f)-(t*f)^2/2

def likelihood (t y f : ℝ) := ENNReal.ofReal (exp (score t y f))

theorem likelihood_measurable (t : ℝ) : Measurable (Function.uncurry (likelihood t)) := by
  unfold Function.uncurry likelihood score
  fun_prop

theorem score_eq (t y f : ℝ) : score t y f = y^2/2-(y-t*f)^2/2 := by unfold score;ring

theorem observe_eq_withDensity_gaussianReal (t f : ℝ) :
    observe t f = (gaussianReal 0 1).withDensity (fun y => likelihood t y f) := by
  rw [observe_apply,gaussianReal_of_var_ne_zero 0 one_ne_zero,
    gaussianReal_of_var_ne_zero (t*f) one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold likelihood score;fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
  change gaussianPDF (t*f) 1 y = gaussianPDF 0 1 y * likelihood t y f
  symm
  simp only [gaussianPDF,likelihood]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal,gaussianPDFReal,mul_assoc,← exp_add]
  simp only [NNReal.coe_one,score]
  congr 3
  ring

theorem lintegral_observe_eq_ofReal_exp (t f g : ℝ) :
    (∫⁻ y, likelihood t y f ∂observe t g) = ENNReal.ofReal (exp ((t*f)*(t*g))) := by
  have he (y) : likelihood t y f = ENNReal.ofReal (exp (-((t*f)^2/2))) *
      ENNReal.ofReal (exp ((t*f)*y)) := by
    rw [likelihood,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,score]
    congr 2
    ring
  simp_rw [he]
  rw [observe_apply,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normal_mgf_lintegral,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,NNReal.coe_one]
  congr 2
  ring

variable (M : Measure ℝ) [IsProbabilityMeasure M]

/-- The posterior of one coordinate with prior `M` and sensitivity `t`. -/
def reverseLaw (t : ℝ) :=
  updateKernel M (likelihood t) (likelihood_measurable t) (Kernel.const _ M)

theorem isMarkovKernel_reverseLaw (t : ℝ) : IsMarkovKernel (reverseLaw M t) := by
  unfold reverseLaw
  infer_instance

attribute [local instance] isMarkovKernel_reverseLaw

theorem isPosterior_observe (t : ℝ) : IsPosterior M (observe t) (reverseLaw M t) :=
  isPosterior_updateKernel (ν := gaussianReal 0 1) (likelihood_measurable t)
    (ae_of_all _ (observe_eq_withDensity_gaussianReal t)) _

theorem lintegral_likelihood_mem_Ioo_zero (t y : ℝ) :
    (∫⁻ f, likelihood t y f ∂M) ∈ Ioo 0 ∞ := by
  have hm : Measurable (likelihood t y) := (likelihood_measurable t).comp measurable_prodMk_left
  constructor
  · by_contra! he
    have hz := (lintegral_eq_zero_iff hm).mp (nonpos_iff_eq_zero.mp he)
    obtain ⟨f,hf⟩ := hz.exists
    exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
      (show ENNReal.ofReal (exp (score t y f)) = 0 from hf)
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (exp (y^2/2))) ?_) ?_
  · intro f
    rw [likelihood,score_eq]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_self _ (by positivity)))
  simp

theorem lintegral_reverseLaw_eq_lintegral_likelihood (t y : ℝ) {G : ℝ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ f, G f ∂reverseLaw M t y) =
      (∫⁻ f, likelihood t y f*G f ∂M)/(∫⁻ f, likelihood t y f ∂M) := by
  rw [reverseLaw,updateKernel_apply,weightedUpdate,
      ite_eq_left (lintegral_likelihood_mem_Ioo_zero M t y),
    lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul M
      (show Measurable (likelihood t y) from (likelihood_measurable t).comp measurable_prodMk_left) hg,smul_eq_mul,ENNReal.div_eq_inv_mul]
  rfl

end NonparametricBayes.HeavyTailedSeries

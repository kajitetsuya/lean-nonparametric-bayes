/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalModel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The law of a covariate and a possibly missing response
Ray and van der Vaart, Annals of Statistics 48 (2020), Section 2 and (2.2), pp. 4–5 of the PDF. The response is recorded with a probability that depends on the covariate. For the true law, the inverse of that probability is bounded. The response probability can take any value between zero and one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes.CausalInference

instance : MeasurableSpace Response := ⊤

instance : DiscreteMeasurableSpace Response := ⟨fun _ => trivial⟩

/-- The probability of a response when it is recorded with probability `e` and is a success with probability `c`. -/
def responseMass (e c : ℝ) : Response → ℝ
  | .missing => 1-e
  | .recorded true => e*c
  | .recorded false => e*(1-c)

/-- The law with the probabilities `responseMass e c`. -/
def responseMeasure (e c : ℝ) : Measure Response :=
  ENNReal.ofReal (1-e) • Measure.dirac .missing+ENNReal.ofReal (e*c) • Measure.dirac (.recorded true)+
    ENNReal.ofReal (e*(1-c)) • Measure.dirac (.recorded false)

theorem isProbabilityMeasure_responseMeasure {e c : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    : IsProbabilityMeasure (responseMeasure e c) := by
  constructor
  simp only [responseMeasure,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
  have h₁ := mul_nonneg he.1 hc.1
  have h₂ := mul_nonneg he.1 (sub_nonneg.mpr hc.2)
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr he.2) h₁,← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr he.2) h₁) h₂,← ENNReal.ofReal_one]
  exact congrArg _ (by ring)

theorem integral_responseMeasure {e c : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (f : Response → ℝ) :
    ∫ o, f o ∂responseMeasure e c = responseMass e c .missing*f .missing+responseMass e c (.recorded true)*f (.recorded true)+
      responseMass e c (.recorded false)*f (.recorded false) := by
  have hi (o : Response) (r : ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac o) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [responseMeasure,integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr he.2),ENNReal.toReal_ofReal (mul_nonneg he.1 hc.1),
    ENNReal.toReal_ofReal (mul_nonneg he.1 (sub_nonneg.mpr hc.2))]
  rfl

variable {Z : Type*} [MeasurableSpace Z]

/-- The conditional law of the response given the covariate. -/
def responseKernel {e c : Z → ℝ} (he : Measurable e) (hc : Measurable c) : Kernel Z Response where
  toFun z := responseMeasure (e z) (c z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [responseMeasure,add_apply,smul_apply,smul_eq_mul]
    fun_prop

/-- The law of an observation when the covariate has law `F`. -/
def causalLaw (F : Measure Z) {e c : Z → ℝ} (he : Measurable e) (hc : Measurable c) : Measure (Z × Response) := F ⊗ₘ responseKernel he hc

/-- The law of an observation at the truth. The function `a` is the inverse of the probability that the response is recorded. -/
abbrev truthLaw (F : Measure Z) {a b : Z → ℝ} (ha : Measurable a) (hb : Measurable b) : Measure (Z × Response) := causalLaw F ha.inv hb

variable {F : Measure Z} [IsProbabilityMeasure F] {e c : Z → ℝ} {he : Measurable e} {hc : Measurable c}

theorem isMarkovKernel_responseKernel (he₁ : ∀ z, e z ∈ Icc (0:ℝ) 1) (hc₁ : ∀ z, c z ∈ Icc (0:ℝ) 1)
    : IsMarkovKernel (responseKernel he hc) :=
  ⟨fun z => isProbabilityMeasure_responseMeasure (he₁ z) (hc₁ z)⟩

theorem isProbabilityMeasure_causalLaw (he₁ : ∀ z, e z ∈ Icc (0:ℝ) 1) (hc₁ : ∀ z, c z ∈ Icc (0:ℝ) 1)
    : IsProbabilityMeasure (causalLaw F he hc) := by
  have := isMarkovKernel_responseKernel (he := he) (hc := hc) he₁ hc₁
  unfold causalLaw
  infer_instance

theorem measurePreserving_fst_causalLaw (he₁ : ∀ z, e z ∈ Icc (0:ℝ) 1)
    (hc₁ : ∀ z, c z ∈ Icc (0:ℝ) 1) : MeasurePreserving Prod.fst (causalLaw F he hc) F := by
  have := isMarkovKernel_responseKernel (he := he) (hc := hc) he₁ hc₁
  exact ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem integral_causalLaw (he₁ : ∀ z, e z ∈ Icc (0:ℝ) 1) (hc₁ : ∀ z, c z ∈ Icc (0:ℝ) 1) {f : Z × Response → ℝ}
    (hf : Integrable f (causalLaw F he hc)) :
    ∫ x, f x ∂causalLaw F he hc = ∫ z, (responseMass (e z) (c z) .missing*f (z,.missing)+
      responseMass (e z) (c z) (.recorded true)*f (z,.recorded true)+responseMass (e z) (c z) (.recorded false)*f (z,.recorded false)) ∂F := by
  have := isMarkovKernel_responseKernel (he := he) (hc := hc) he₁ hc₁
  rw [causalLaw,Measure.integral_compProd hf]
  exact integral_congr_ae (ae_of_all _ fun z => integral_responseMeasure (he₁ z) (hc₁ z) _)

section Truth
variable {a b : Z → ℝ} {ha : Measurable a} {hb : Measurable b} {A : ℝ}

omit [MeasurableSpace Z] in
theorem inv_mem (ha₁ : ∀ z, a z ∈ Icc 1 A) (z : Z) : (a z)⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr (zero_le_one.trans (ha₁ z).1),inv_le_one_of_one_le₀ (ha₁ z).1⟩

theorem measurable_response {β : Type*} [MeasurableSpace β] (f : Response → β) : Measurable fun x : Z × Response => f x.2 :=
  (Measurable.of_discrete (f := f)).comp measurable_snd

theorem measurable_multiplierError (ha : Measurable a) : Measurable (multiplierError a) :=
  ((measurable_response observed).mul (ha.comp measurable_fst)).sub_const 1

omit [MeasurableSpace Z] in
theorem abs_multiplierError_le (ha₁ : ∀ z, a z ∈ Icc 1 A) (x : Z × Response) :
    |multiplierError a x| ≤ A := by
  obtain ⟨h₁,h₂⟩ := ha₁ x.1
  obtain ⟨h₃,h₄⟩ := observed_mem x.2
  unfold multiplierError
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h₃ (zero_le_one.trans h₁),mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans h₁)]

/-- The multiplier has conditional mean zero given the covariate. -/
theorem integral_truthLaw_eq_zero (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    {f : Z → ℝ} (hf : Measurable f) (hf₁ : ∀ z, |f z| ≤ 1) :
    ∫ x, multiplierError a x*f x.1 ∂truthLaw F ha hb = 0 := by
  have := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  rw [integral_causalLaw (inv_mem ha₁) hb₁]
  · refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
    have h₀ : a z ≠ 0 := (zero_lt_one.trans_le (ha₁ z).1).ne'
    simp only [responseMass,multiplierError,observed]
    field_simp
    ring
  · refine Integrable.of_bound ((measurable_multiplierError ha).mul (hf.comp measurable_fst)).aestronglyMeasurable A (ae_of_all _ fun x => ?_)
    rw [norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf₁ x.1)).trans (abs_multiplierError_le ha₁ x)

/-- The mean of a function of the covariate. -/
theorem integral_covariate (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) {f : Z → ℝ} (hf : Measurable f) :
    ∫ x, f x.1 ∂truthLaw F ha hb = ∫ z, f z ∂F := by
  have hp := measurePreserving_fst_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have h := integral_map (f := f) hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.symm

omit [MeasurableSpace Z] in
theorem abs_observed_le_sq (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (x : Z × Response) :
    |observed x.2*a x.1^2*(b x.1*(1-b x.1))| ≤ A^2 := by
  obtain ⟨h₁,h₂⟩ := ha₁ x.1
  obtain ⟨h₃,h₄⟩ := observed_mem x.2
  obtain ⟨h₅,h₆⟩ := hb₁ x.1
  have h₇ : b x.1*(1-b x.1) ≤ 1 := by nlinarith
  have h₈ : 0 ≤ b x.1*(1-b x.1) := mul_nonneg h₅ (by linarith)
  have h₉ : a x.1^2 ≤ A^2 := by gcongr
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg h₃ (sq_nonneg _)) h₈)]
  calc _ ≤ 1*A^2*1 := by gcongr
    _ = _ := by ring

/-- The information in the recorded responses. -/
theorem integral_truthLaw_eq (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) :
    ∫ x, observed x.2*a x.1^2*(b x.1*(1-b x.1)) ∂truthLaw F ha hb = ∫ z, a z*(b z*(1-b z)) ∂F := by
  have := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  rw [integral_causalLaw (inv_mem ha₁) hb₁]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h₀ : a z ≠ 0 := (zero_lt_one.trans_le (ha₁ z).1).ne'
    simp only [responseMass,observed]
    field_simp
    ring
  · refine Integrable.of_bound ?_ (A^2) (ae_of_all _ (abs_observed_le_sq ha₁ hb₁))
    exact (((measurable_response observed).mul ((ha.comp measurable_fst).pow_const 2)).mul
      ((hb.comp measurable_fst).mul ((hb.comp measurable_fst).const_sub 1))).aestronglyMeasurable

end Truth

end NonparametricBayes.CausalInference

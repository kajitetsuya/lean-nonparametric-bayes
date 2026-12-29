/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardGaussian

/-! # The posterior law and its restriction to a set
The comparison of the posterior law on all parameters with the posterior law on a set A of large posterior mass. The ratios in the conditions (Q) and (T) of Castillo and van der Pas, arXiv:2005.02889v3, pp. 8 and 10 of the PDF, have the integral over all parameters in the denominator.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.PosteriorMass
open HazardExpansion HazardCoefficient HazardGaussian

variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}

/-- The likelihood. -/
def like (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) (θ : Θ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (logLik ν d (lam θ)))

/-- The integral of the likelihood over a set. -/
def total (Pi : Measure Θ) (A : Set Θ) (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) : ℝ≥0∞ := ∫⁻ θ in A, like ν d lam θ ∂Pi

/-- The posterior law. -/
def posterior (Pi : Measure Θ) (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) : Measure Θ := localLaw Pi univ ν d lam

/-- The ratio of the conditions (Q) and (T), with the whole space in the denominator. -/
def fullRatio (Pi : Measure Θ) (A : Set Θ) (ν : Measure ℝ) (d : Fin n → ℝ × Bool) (lam : Θ → ℝ → ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (total Pi univ ν d lam)⁻¹*∫⁻ θ in A, ENNReal.ofReal (Real.exp (logLik ν d (tilt (lam θ) h (t/√(n : ℝ))))) ∂Pi

variable {Pi : Measure Θ} {A A' E : Set Θ} {ν : Measure ℝ} {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {h : ℝ → ℝ} {t : ℝ}

theorem localLaw_apply (hE : MeasurableSet E) : localLaw Pi A ν d lam E = (total Pi A ν d lam)⁻¹*total Pi (E ∩ A) ν d lam := by
  rw [localLaw,smul_apply,withDensity_apply _ hE,Measure.restrict_restrict hE,smul_eq_mul]
  rfl

theorem posterior_apply (hE : MeasurableSet E) : posterior Pi ν d lam E = (total Pi univ ν d lam)⁻¹*total Pi E ν d lam := by
  rw [posterior,localLaw_apply hE,inter_univ]

theorem total_mono (h : A' ⊆ A) : total Pi A' ν d lam ≤ total Pi A ν d lam := lintegral_mono_set h

/-- The posterior law is a probability measure if the total integral is positive and finite. -/
theorem isProbabilityMeasure_posterior (h₀ : total Pi univ ν d lam ≠ 0)
    (h₁ : total Pi univ ν d lam ≠ ⊤) : IsProbabilityMeasure (posterior Pi ν d lam) :=
  ⟨by rw [posterior_apply MeasurableSet.univ,ENNReal.inv_mul_cancel h₀ h₁]⟩

theorem isProbabilityMeasure_localLaw (hA : MeasurableSet A) (h₁ : total Pi univ ν d lam ≠ ⊤)
    (hm : posterior Pi ν d lam A ≠ 0) : IsProbabilityMeasure (localLaw Pi A ν d lam) := by
  rw [posterior_apply hA] at hm
  refine ⟨?_⟩
  rw [localLaw_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel (right_ne_zero_of_mul hm) (ne_top_of_le_ne_top h₁ (total_mono (subset_univ A)))

/-- The reciprocal of the total integral over A. -/
theorem inv_total (hA : MeasurableSet A) (h₀ : total Pi univ ν d lam ≠ 0) (h₁ : total Pi univ ν d lam ≠ ⊤) : (total Pi A ν d lam)⁻¹ = (posterior Pi ν d lam A)⁻¹*(total Pi univ ν d lam)⁻¹ := by
  rw [posterior_apply hA,ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr h₁)) (Or.inl (ENNReal.inv_ne_top.mpr h₀)),inv_inv,mul_right_comm,ENNReal.mul_inv_cancel h₀ h₁,one_mul]

/-- The ratio normalized on A. -/
theorem shiftRatio_eq (hA : MeasurableSet A) (h₀ : total Pi univ ν d lam ≠ 0) (h₁ : total Pi univ ν d lam ≠ ⊤) : shiftRatio Pi A ν d lam h t = (posterior Pi ν d lam A)⁻¹*fullRatio Pi A ν d lam h t := by
  have e := inv_total (d := d) (lam := lam) (Pi := Pi) (ν := ν) hA h₀ h₁
  change (total Pi A ν d lam)⁻¹*_ = _
  rw [e,mul_assoc]
  rfl

theorem fullRatio_mono (h' : A' ⊆ A) : fullRatio Pi A' ν d lam h t ≤ fullRatio Pi A ν d lam h t := mul_le_mul' le_rfl (lintegral_mono_set h')

/-- The posterior mass of a set is at most its mass under the restricted law plus the mass outside A. -/
theorem posterior_le (hA : MeasurableSet A) (hE : MeasurableSet E) : posterior Pi ν d lam E ≤ localLaw Pi A ν d lam E+posterior Pi ν d lam Aᶜ := by
  refine (measure_mono (t := (E ∩ A) ∪ Aᶜ) fun θ hθ => ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  · by_cases h : θ ∈ A
    · exact Or.inl ⟨hθ,h⟩
    · exact Or.inr h
  · rw [posterior_apply (hE.inter hA),localLaw_apply hE]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (total_mono (subset_univ A))) le_rfl

/-- Integrals under the law on a smaller set. -/
theorem lintegral_local_le (hA' : MeasurableSet A') (h' : A' ⊆ A) (h₀ : total Pi univ ν d lam ≠ 0) (h₁ : total Pi univ ν d lam ≠ ⊤) (hL : Measurable fun θ => logLik ν d (lam θ)) {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, g θ ∂localLaw Pi A' ν d lam ≤ (posterior Pi ν d lam A')⁻¹*∫⁻ θ, g θ ∂localLaw Pi A ν d lam := by
  rw [lintegral_localLaw hL hg,lintegral_localLaw hL hg]
  change (total Pi A' ν d lam)⁻¹*_ ≤ _*((total Pi A ν d lam)⁻¹*_)
  rw [inv_total hA' h₀ h₁,mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.inv_le_inv.mpr (total_mono (subset_univ A))) (lintegral_mono_set h'))

/-- Integrals of bounded functions under the posterior law and under its restriction. -/
theorem integral_local_close_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hA : MeasurableSet A) (h₀ : total Pi univ ν d lam ≠ 0) (h₁ : total Pi univ ν d lam ≠ ⊤)
      (hm : posterior Pi ν d lam A ≠ 0) {f : Θ → F}
        (hf : AEStronglyMeasurable f (posterior Pi ν d lam)) (hb : ∀ θ, ‖f θ‖ ≤ 1) :
    ‖∫ θ, f θ ∂posterior Pi ν d lam-∫ θ, f θ ∂localLaw Pi A ν d lam‖ ≤ 2*(posterior Pi ν d lam).real Aᶜ := by
  have hp := isProbabilityMeasure_posterior h₀ h₁
  let P := posterior Pi ν d lam
  have e : localLaw Pi A ν d lam = (P A)⁻¹ • P.restrict A := by
    refine Measure.ext fun E hE => ?_
    rw [smul_apply,Measure.restrict_apply hE,smul_eq_mul,localLaw_apply hE,inv_total hA h₀ h₁,posterior_apply (hE.inter hA),mul_assoc]
  have i : Integrable f P := Integrable.of_bound hf 1 (ae_of_all _ hb)
  have r₀ : 0 < P.real A := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have r₁ : P.real Aᶜ = 1-P.real A := probReal_compl_eq_one_sub hA
  have b₁ : ‖∫ θ in A, f θ ∂P‖ ≤ P.real A := by
    have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := A) (f := f) (C := 1) (measure_lt_top _ _) fun θ _ => hb θ
    simpa using this
  have b₂ : ‖∫ θ in Aᶜ, f θ ∂P‖ ≤ P.real Aᶜ := by
    have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := Aᶜ) (f := f) (C := 1) (measure_lt_top _ _) fun θ _ => hb θ
    simpa using this
  have e₁ : ∫ θ, f θ ∂P-∫ θ, f θ ∂localLaw Pi A ν d lam = ∫ θ in Aᶜ, f θ ∂P-((P.real A)⁻¹-1) • ∫ θ in A, f θ ∂P := by
    rw [e,integral_smul_measure,← integral_add_compl hA i,ENNReal.toReal_inv,sub_smul,one_smul]
    change _-(P.real A)⁻¹ • _ = _
    abel
  change ‖∫ θ, f θ ∂P-_‖ ≤ _
  rw [e₁]
  refine (norm_sub_le _ _).trans ?_
  have r₂ : 0 ≤ (P.real A)⁻¹-1 := by
    have : 1 ≤ (P.real A)⁻¹ := (one_le_inv₀ r₀).mpr measureReal_le_one
    linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r₂]
  have b₃ := mul_le_mul_of_nonneg_left b₁ r₂
  have e₂ : ((P.real A)⁻¹-1)*P.real A = P.real Aᶜ := by
    rw [r₁,sub_mul,inv_mul_cancel₀ r₀.ne',one_mul]
  change _ ≤ 2*P.real Aᶜ
  linarith

end NonparametricBayes.PosteriorMass
end

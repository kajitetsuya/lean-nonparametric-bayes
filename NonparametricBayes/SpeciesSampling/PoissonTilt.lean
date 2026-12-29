/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.MeasureLaplace

/-! # Exponential tilting of Poisson random measures
GV (2017), Section 14.7, p. 484. The density exp(-∫ g dN) with respect to the law of a Poisson random measure changes the intensity ν to exp(-g)ν. The normalizing constant is the transform at g. If the constant is zero, both sides are zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PoissonTilt
open FinitePoisson

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {g : X → ℝ≥0∞}

/-- The exponent in the transform. -/
def exponent (ν : Measure X) (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, 1-expNeg (g x) ∂ν

theorem expNeg_ne_zero {x : ℝ≥0∞} (hx : x ≠ ⊤) : expNeg x ≠ 0 := by
  rw [expNeg,Ne,ENNReal.inv_eq_zero,EReal.exp_eq_top_iff,EReal.coe_ennreal_eq_top_iff]
  exact hx

theorem expNeg_ne_top (x : ℝ≥0∞) : expNeg x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (expNeg_le_one x)

/-- The tilted intensity. -/
abbrev tilted (ν : Measure X) (g : X → ℝ≥0∞) : Measure X := ν.withDensity fun x => expNeg (g x)

omit [SFinite ν] in
theorem exponent_add (hg : Measurable g) {f : X → ℝ≥0∞} (hf : Measurable f) : exponent ν (fun x => g x+f x) = exponent ν g+exponent (tilted ν g) f := by
  have h₁ : Measurable fun x => expNeg (g x) := measurable_expNeg.comp hg
  have h₂ : Measurable fun x => expNeg (f x) := measurable_expNeg.comp hf
  have h₃ : Measurable fun x => 1-expNeg (f x) := measurable_const.sub h₂
  have h₄ : Measurable fun x => 1-expNeg (g x) := measurable_const.sub h₁
  rw [exponent,exponent,exponent,lintegral_withDensity_eq_lintegral_mul ν h₁ h₃,← lintegral_add_left h₄]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [expNeg_add,ENNReal.mul_sub fun _ _ => expNeg_ne_top _,mul_one]
  exact (tsub_add_tsub_cancel (expNeg_le_one _) (mul_le_of_le_one_right' (expNeg_le_one _))).symm

/-- The change of intensity under an exponential density. -/
theorem lintegral_law_eq_expNeg (hg : Measurable g) {H : Measure X → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ N, expNeg (∫⁻ x, g x ∂N)*H N ∂PoissonProcess.law ν = expNeg (exponent ν g)*∫⁻ N, H N ∂PoissonProcess.law (tilted ν g) := by
  let D (N : Measure X) := expNeg (∫⁻ x, g x ∂N)
  have hD : Measurable D := measurable_expNeg.comp (Measure.measurable_lintegral hg)
  have hL : ∫⁻ N, D N ∂PoissonProcess.law ν = expNeg (exponent ν g) :=
      PoissonProcess.lintegral_law_eq_expNeg ν hg
  by_cases h : exponent ν g = ⊤
  · rw [h,expNeg_top] at hL
    rw [h,expNeg_top,zero_mul]
    have h₁ := (lintegral_eq_zero_iff hD).mp hL
    refine (lintegral_congr_ae (h₁.mono fun N hN => ?_)).trans lintegral_zero
    change D N*H N = 0
    rw [hN,Pi.zero_apply,zero_mul]
  · let c := expNeg (exponent ν g)
    have hc : c ≠ 0 := expNeg_ne_zero h
    have hc' : c ≠ ⊤ := expNeg_ne_top _
    let μ := c⁻¹ • (PoissonProcess.law ν).withDensity D
    have hμ (H : Measure X → ℝ≥0∞) (hH : Measurable H) : ∫⁻ N, H N ∂μ = c⁻¹*∫⁻ N, D N*H N ∂PoissonProcess.law ν := by
      rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ hD hH,smul_eq_mul]
      rfl
    have : IsProbabilityMeasure μ := ⟨by
      have h₁ := hμ (fun _ => 1) measurable_const
      simp only [mul_one] at h₁
      rw [hL,ENNReal.inv_mul_cancel hc hc',lintegral_one] at h₁
      exact h₁⟩
    have h₂ : μ = PoissonProcess.law (tilted ν g) := by
      refine MeasureLaplace.poisson_unique fun f hf => ?_
      have h₄ : Measurable fun N : Measure X => expNeg (∫⁻ x, f x ∂N) := measurable_expNeg.comp (Measure.measurable_lintegral hf)
      rw [hμ _ h₄]
      have h₃ (N : Measure X) : D N*expNeg (∫⁻ x, f x ∂N) = expNeg (∫⁻ x, g x+f x ∂N) := by
        rw [lintegral_add_left hg,expNeg_add]
      simp_rw [h₃]
      have h₅ : ∫⁻ N, expNeg (∫⁻ x, g x+f x ∂N) ∂PoissonProcess.law ν =
          expNeg (∫⁻ x, 1-expNeg (g x+f x) ∂ν) :=
            PoissonProcess.lintegral_law_eq_expNeg ν (hg.add hf)
      rw [h₅]
      change c⁻¹*expNeg (exponent ν fun x => g x+f x) = expNeg (exponent (tilted ν g) f)
      rw [exponent_add hg hf,expNeg_add,← mul_assoc,ENNReal.inv_mul_cancel hc hc',one_mul]
    rw [← h₂,hμ H hH,← mul_assoc,ENNReal.mul_inv_cancel hc hc',one_mul]

end NonparametricBayes.PoissonTilt

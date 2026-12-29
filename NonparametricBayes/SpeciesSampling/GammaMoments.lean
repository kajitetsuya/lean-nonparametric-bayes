/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.MomentSeries
public import NonparametricBayes.PolyaTree.ExponentialCenter

/-! # Moments of a gamma variable times an independent variable
Used for GV (2017), Lemma 14.39, p. 471. The first two moments of a gamma variable times a function of an independent variable, and a bound for the tail of the second moment of such a product.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open NonparametricBayes.SpeciesSampling (rising)
namespace NonparametricBayes.GammaMoments

theorem integral_gammaCell_eq_rising (a : ℝ≥0) (n : ℕ) : ∫ x, x^n ∂gammaCell a = rising a n := by
  have h₀ : ∀ᵐ x ∂gammaCell a, 0 ≤ x := (gammaCell_support a).mono fun _ h => h.1
  have h₁ : 0 ≤ rising a n := Finset.prod_nonneg fun i _ => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (h₀.mono fun x hx => pow_nonneg hx n)
      (measurable_id.pow_const n).aestronglyMeasurable,← ENNReal.toReal_ofReal h₁,←
        MomentSeries.gamma_moment_eq n a]
  refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
  filter_upwards [h₀] with x hx using ENNReal.ofReal_pow hx n

theorem integral_gammaCell_eq_one_add (a : ℝ≥0) : ∫ x, x^2 ∂gammaCell a = a*(1+a) := by
  rw [integral_gammaCell_eq_rising,rising]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero]
  push_cast
  ring

theorem integral_gammaCell_eq (a : ℝ≥0) : ∫ x, x^3 ∂gammaCell a = a*(1+a)*(2+a) := by
  rw [integral_gammaCell_eq_rising,rising]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero]
  push_cast
  ring

theorem gamma_memLp (a : ℝ≥0) : MemLp (fun x : ℝ => x) 2 (gammaCell a) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (gammaCell_pow_integrable a 2)

variable {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ]

theorem integral_prod_gammaCell_eq_integral (a : ℝ≥0) (g : Θ → ℝ) : ∫ z,
    z.1*g z.2 ∂(gammaCell a).prod ρ = a*∫ θ, g θ ∂ρ := by
  rw [integral_prod_mul (fun x : ℝ => x) g,NonparametricBayes.integral_gammaCell_eq]

theorem integral_prod_gammaCell_eq (a : ℝ≥0) (g : Θ → ℝ) : ∫ z, z.1^2*g z.2 ∂(gammaCell a).prod ρ =
    a*(1+a)*∫ θ, g θ ∂ρ := by
  rw [integral_prod_mul (fun x : ℝ => x^2) g,integral_gammaCell_eq_one_add]

omit [IsProbabilityMeasure ρ] in
theorem cell_memLp (a : ℝ≥0) {g : Θ → ℝ} (hg : MemLp g 2 ρ) : MemLp (fun z : ℝ × Θ => z.1*g z.2) 2 ((gammaCell a).prod ρ) := by
  refine (memLp_two_iff_integrable_sq ((measurable_fst.aestronglyMeasurable).mul hg.aestronglyMeasurable.comp_snd)).mpr ?_
  have h := (gammaCell_pow_integrable a 2).mul_prod hg.integrable_sq
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  change z.1^2*g z.2^2 = (z.1*g z.2)^2
  ring

/-- The tail of the second moment of a product is small if one factor has a small tail and the other factor has a third moment. -/
theorem indicator_setOf_lt_le {u y r R : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (hr : 0 < r) (hR : 0 < R) :
    {x : ℝ | r < x}.indicator (fun x => x^2) (u*y) ≤ u^2*{x : ℝ | R < x}.indicator (fun x => x^2) y+u^3*(R^3/r) := by
  have h₀ : 0 ≤ u^3*(R^3/r) := by positivity
  by_cases h : r < u*y
  · rw [indicator_of_mem (s := {x : ℝ | r < x}) h]
    by_cases h' : R < y
    · rw [indicator_of_mem (s := {x : ℝ | R < x}) h']
      nlinarith
    · rw [indicator_of_notMem (s := {x : ℝ | R < x}) h',mul_zero,zero_add]
      have h₁ : y ≤ R := not_lt.mp h'
      have h₂ : (u*y)^2*r ≤ (u*y)^3 := by nlinarith [sq_nonneg (u*y)]
      have h₃ : (u*y)^3 ≤ (u*R)^3 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₁ hu) 3
      rw [← mul_div_assoc,le_div_iff₀ hr,← mul_pow]
      exact h₂.trans h₃
  · rw [indicator_of_notMem (s := {x : ℝ | r < x}) h]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)) h₀

omit [IsProbabilityMeasure ρ] in
theorem integrable_tail {g : Θ → ℝ} (hg : MemLp g 2 ρ) (R : ℝ) : Integrable (fun θ => {x : ℝ | R < x}.indicator (fun x => x^2) (g θ)) ρ := by
  refine hg.integrable_sq.mono (((measurable_id.pow_const 2).indicator measurableSet_Ioi).comp_aemeasurable hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  by_cases h : R < g θ
  · rw [indicator_of_mem (s := {x : ℝ | R < x}) h]
  · rw [indicator_of_notMem (s := {x : ℝ | R < x}) h,norm_zero]
    exact norm_nonneg _

/-- The tail of the second moment of a gamma variable times an independent variable. -/
theorem integral_prod_gammaCell_le (a : ℝ≥0) {g : Θ → ℝ} (hg : MemLp g 2 ρ) (h₀ : ∀ θ, 0 ≤ g θ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫ z, {x : ℝ | r < x}.indicator (fun x => x^2) (z.1*g z.2) ∂(gammaCell a).prod ρ ≤ a*(1+a)*(∫ θ, {x : ℝ | R < x}.indicator (fun x => x^2) (g θ) ∂ρ)+a*(1+a)*(2+a)*(R^3/r) := by
  let T (θ : Θ) : ℝ := {x : ℝ | R < x}.indicator (fun x => x^2) (g θ)
  have h₁ : ∀ᵐ z ∂(gammaCell a).prod ρ, 0 ≤ z.1 := Measure.quasiMeasurePreserving_fst.ae ((gammaCell_support a).mono fun _ h => h.1)
  have h₂ : Integrable (fun z : ℝ × Θ => z.1^2*T z.2) ((gammaCell a).prod ρ) := (gammaCell_pow_integrable a 2).mul_prod (integrable_tail hg R)
  have h₃ : Integrable (fun z : ℝ × Θ => z.1^3*(R^3/r)) ((gammaCell a).prod ρ) := ((gammaCell_pow_integrable a 3).comp_fst ρ).mul_const _
  have h₄ : ∫ z, z.1^3*(R^3/r) ∂(gammaCell a).prod ρ = a*(1+a)*(2+a)*(R^3/r) := by
    rw [integral_mul_const,integral_fun_fst (fun x : ℝ => x^3),integral_gammaCell_eq]
    simp
  refine (integral_mono_ae (integrable_tail (cell_memLp a hg) r) (h₂.add h₃) ?_).trans_eq ?_
  · filter_upwards [h₁] with z hz using indicator_setOf_lt_le hz (h₀ z.2) hr hR
  · change ∫ z, z.1^2*T z.2+z.1^3*(R^3/r) ∂(gammaCell a).prod ρ = _
    rw [integral_add h₂ h₃,integral_prod_gammaCell_eq a T,h₄]

end NonparametricBayes.GammaMoments

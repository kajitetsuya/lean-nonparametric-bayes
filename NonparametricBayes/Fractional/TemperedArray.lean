/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TemperedCoordinate

/-! # Independent fractional updates with different coordinate prices
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1 and 3, PDF pp. 6–8. The displayed product
kernel uses the ordinary unit-noise sampling space. The price
bound holds on every finite coordinate set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isMarkovKernel_scalar isMarkovKernel_observe isMarkovKernel_dataLaw
    isMarkovKernel_productUpdate

variable {I : Type*}

def array (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)] (ρ : ℝ) (t : I → ℝ) :=
  coordinateKernel (X := fun _ : I => ℝ) (Y := fun _ => ℝ) (fun i => scalar (M i) ρ (t i))

theorem isMarkovKernel_array (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)] (ρ : ℝ)
    (t : I → ℝ) :
    IsMarkovKernel (array M ρ t) := by unfold array;infer_instance

attribute [local instance] isMarkovKernel_array

variable (M : I → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)] {ρ : ℝ}

theorem array_one (t : I → ℝ) : array M 1 t = productUpdate M t := by
  unfold array productUpdate
  simp_rw [scalar_one]

theorem lintegral_dataLaw_eq (t g : I → ℝ) (G : I → ℝ → ℝ≥0∞)
    (hm : ∀ i, Measurable (G i)) (B : Finset I) :
    (∫⁻ y, ∫⁻ f, ∏ i ∈ B, G i (f i) ∂array M ρ t y ∂dataLaw t g) =
      ∏ i ∈ B, ∫⁻ z, ∫⁻ x, G i x ∂scalar (M i) ρ (t i) z ∂observe (t i) (g i) := by
  have he (y : I → ℝ) :
      (∫⁻ f, ∏ i ∈ B, G i (f i) ∂array M ρ t y) =
      ∏ i ∈ B, ∫⁻ x, G i x ∂scalar (M i) ρ (t i) (y i) :=
    lintegral_infinitePi_eq_prod_lintegral (fun i => scalar (M i) ρ (t i) (y i)) G hm B
  simp_rw [he]
  exact lintegral_infinitePi_eq_prod_lintegral (fun i => observe (t i) (g i))
    (fun i z => ∫⁻ x, G i x ∂scalar (M i) ρ (t i) z)
    (fun i => (hm i).lintegral_kernel) B

def comparisonMass (M : Measure ℝ) (ρ t g : ℝ) :=
  TemperedPosterior.reserve M (fun u => price ρ/2*(t*(u-g))^2)

def weighted (B : Finset I) (t g f : I → ℝ) := ∑ i ∈ B, (t i*(f i-g i))^2

theorem sq_prod_comparisonMass_le_one (hr : 0 < ρ) (hu : ρ < 1) (t g : I → ℝ) (B : Finset I) :
    (∏ i ∈ B, comparisonMass (M i) ρ (t i) (g i))^2 *
    (∫⁻ y, ∫⁻ f, e (benefit ρ * weighted B t g f) ∂array M ρ t y ∂dataLaw t g) ≤ 1 := by
  let G (i : I) (z : ℝ) := e (benefit ρ*(t i*(z-g i))^2)
  have hm (i) : Measurable (G i) := e_measurable.comp (by fun_prop)
  have he (f) : e (benefit ρ * weighted B t g f) = ∏ i ∈ B, G i (f i) := by
    unfold G e weighted
    rw [Finset.mul_sum,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  simp_rw [he]
  rw [lintegral_dataLaw_eq M t g G hm B,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact (Finset.prod_le_prod (s := B) (fun i _ => scalar_le (M i) hr hu (t i) (g i))).trans_eq
    (Finset.prod_const_one)

theorem lintegral_dataLaw_le_e (hr : 0 < ρ) (hu : ρ < 1) (t g : I → ℝ) (B : Finset I)
    {b z : ℝ} (h : e (-b) ≤ ∏ i ∈ B, comparisonMass (M i) ρ (t i) (g i)) :
    (∫⁻ y, array M ρ t y {f | z < weighted B t g f} ∂dataLaw t g) ≤
      e (2*b-benefit ρ*z) := by
  have he (y) : e (benefit ρ*z) * array M ρ t y {f | z < weighted B t g f} ≤
      ∫⁻ f, e (benefit ρ*weighted B t g f) ∂array M ρ t y := by
    have hm : MeasurableSet {f | z < weighted B t g f} :=
      measurableSet_lt measurable_const (by unfold weighted;fun_prop)
    rw [← setLIntegral_const]
    refine le_trans ?_ (setLIntegral_le_lintegral {f | z < weighted B t g f} _)
    exact setLIntegral_mono' hm fun f hf => e_mono
      (mul_le_mul_of_nonneg_left (le_of_lt hf) (benefit_pos hr hu).le)
  let c := -b + -b + benefit ρ*z
  apply (ENNReal.mul_le_mul_iff_right (e_pos c).ne' ENNReal.ofReal_ne_top).mp
  rw [← e_add,show c+(2*b-benefit ρ*z) = 0 by unfold c;ring,e_zero]
  unfold c
  rw [e_add,e_add (-b),← sq,mul_assoc,← lintegral_const_mul' _ _ (show e (benefit ρ*z) ≠ ∞ from ENNReal.ofReal_ne_top)]
  refine (mul_le_mul' ?_ (lintegral_mono he)).trans (sq_prod_comparisonMass_le_one M hr hu t g B)
  rw [sq,sq]
  exact mul_le_mul' h h

end NonparametricBayes.TemperedPosterior

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NormalizedEnergy
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Smoothing signed densities by a Markov transition
GV (2017), Lemma 9.11, pp. 243–244. Only pointwise positivity,
joint measurability, and normalization of the transition are used.
Input and output reference spaces can be different.
-/
@[expose] public section
noncomputable section
open MeasureTheory
namespace NonparametricBayes
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {k : X → Y → ℝ} {p q d : X → ℝ}

def SmoothingDensity (ν : Measure Y) (k : X → Y → ℝ) : Prop :=
  Measurable (Function.uncurry k) ∧ (∀ x y, 0 ≤ k x y) ∧ ∀ x, IsUnitDensity ν (k x)

def smoothProfile (μ : Measure X) (k : X → Y → ℝ) (p : X → ℝ) (y : Y) : ℝ :=
  ∫ x, p x*k x y ∂μ

omit [MeasurableSpace Y] in
theorem smoothProfile_scale_eq (μ : Measure X) (k : X → Y → ℝ)
    (p : X → ℝ) (a : ℝ) (y : Y) :
    smoothProfile μ k (fun x => a*p x) y = a*smoothProfile μ k p y := by
  simp only [smoothProfile,mul_assoc,integral_const_mul]

theorem SmoothingDensity.nonneg (h : SmoothingDensity ν k)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (y : Y) : 0 ≤ smoothProfile μ k p y :=
  integral_nonneg_of_ae (hp.mono fun x hx => mul_nonneg hx (h.2.1 x y))

theorem SmoothingDensity.measurable [SFinite μ] (h : SmoothingDensity ν k)
    (hp : Measurable p) : Measurable (smoothProfile μ k p) := by
  have hm : Measurable (fun z : X × Y => p z.1*k z.1 z.2) := (hp.comp measurable_fst).mul h.1
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

variable [SFinite μ] [SFinite ν]

omit [SFinite μ] in
theorem SmoothingDensity.integrable_joint (h : SmoothingDensity ν k)
    (hp : Measurable p) (hi : Integrable p μ) :
    Integrable (fun z : X × Y => p z.1*k z.1 z.2) (μ.prod ν) := by
  have hm : Measurable (fun z : X × Y => p z.1*k z.1 z.2) := (hp.comp measurable_fst).mul h.1
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => (h.2.2 x).2.2.1.const_mul (p x),?_⟩
  refine hi.abs.congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.2.1 x _),
    integral_const_mul,(h.2.2 x).2.2.2,mul_one]

theorem SmoothingDensity.integral_smoothProfile_eq_integral (h : SmoothingDensity ν k)
    (hp : Measurable p) (hi : Integrable p μ) :
    (∫ y, smoothProfile μ k p y ∂ν) = ∫ x, p x ∂μ := by
  refine (integral_integral_swap (f := fun x y => p x*k x y) (h.integrable_joint hp hi)).symm.trans
      ?_
  exact integral_congr_ae (ae_of_all _ fun x => by
    change (∫ y, p x*k x y ∂ν) = p x
    rw [integral_const_mul,(h.2.2 x).2.2.2,mul_one])

theorem SmoothingDensity.isUnitDensity_smoothProfile (h : SmoothingDensity ν k)
    (hp : IsUnitDensity μ p) :
    IsUnitDensity ν (smoothProfile μ k p) :=
  ⟨h.measurable hp.1,ae_of_all _ (h.nonneg hp.2.1),
    (h.integrable_joint hp.1 hp.2.2.1).integral_prod_right,(h.integral_smoothProfile_eq_integral
      hp.1 hp.2.2.1).trans hp.2.2.2⟩

theorem SmoothingDensity.ae_abs_smoothProfile_le_smoothProfile (h : SmoothingDensity ν k)
    (hp : Measurable p) (hi : Integrable p μ)
    (hq : Measurable q) (hj : Integrable q μ)
    (hd : Measurable d) (hl : Integrable d μ) (he : ∀ᵐ x ∂μ, |p x-q x| ≤ d x) :
    ∀ᵐ y ∂ν, |smoothProfile μ k p y-smoothProfile μ k q y| ≤ smoothProfile μ k d y := by
  filter_upwards [(h.integrable_joint hp hi).prod_left_ae,(h.integrable_joint hq hj).prod_left_ae,
    (h.integrable_joint hd hl).prod_left_ae] with y hy hy' hy''
  unfold smoothProfile
  rw [← integral_sub hy hy']
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hy.sub hy').abs hy'' ?_)
  filter_upwards [he] with x hx
  change |p x*k x y-q x*k x y| ≤ d x*k x y
  rw [← sub_mul,abs_mul,abs_of_nonneg (h.2.1 x y)]
  exact mul_le_mul_of_nonneg_right hx (h.2.1 x y)

end NonparametricBayes

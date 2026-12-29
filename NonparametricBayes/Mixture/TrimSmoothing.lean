/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.TrimProfile
public import NonparametricBayes.Mixture.SmoothingProfile
public import NonparametricBayes.Mixture.SignedApproximation

/-! # From signed smoothing to a supported probability mixture
GV (2017), Lemma 9.11, pp. 243–244. The input reference density
controls the cost of truncation, while the target can live on
a different space. At target zeros only an upper bound on the
signed approximation is needed.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SigmaFinite ν]
    {k : X → Y → ℝ} {u t d : X → ℝ} {p e : Y → ℝ} {E : Set X}

theorem SmoothingDensity.exists_trim (h : SmoothingDensity ν k) (hu : IsUnitDensity μ u)
    (hp : IsUnitDensity ν p) (hE : MeasurableSet E) (ht : Measurable t)
    (hi : Integrable t μ) (hd : Measurable d) (hj : Integrable d μ)
    (ht' : ∀ᵐ x ∂μ, 0 ≤ d x ∧ |t x-u x| ≤ u x/2+d x)
    (hm : (∫ x, d x ∂μ)+2*(∫ x in Eᶜ, u x ∂μ) < 1/2)
    (he : Integrable e ν)
    (ha : ∀ᵐ y ∂ν, 0 ≤ e y ∧
      (0 < p y → (p y-smoothProfile μ k t y)^2 ≤ p y*e y) ∧
      (p y = 0 → smoothProfile μ k t y ≤ e y)) :
    ∃ f : X → ℝ, IsUnitDensity μ f ∧ (∀ x ∉ E, f x = 0) ∧
      hellingerSq (profileLaw ν p) (profileLaw ν (smoothProfile μ k f)) ≤
        ENNReal.ofReal (4*((∫ y, e y ∂ν)+(∫ x, d x ∂μ)+2*(∫ x in Eᶜ, u x ∂μ))) := by
  let m := ∫ x, trimProfile E t x ∂μ
  have hm' : 0 < m := by
    unfold m
    linarith [hu.trim_mass_le hE hi hj ht']
  let f := fun x => trimProfile E t x/m
  have ht₀ := trimProfile_measurable hE ht
  have ht₁ := trimProfile_integrable hE hi
  have hf : IsUnitDensity μ f :=
    isUnitDensity_integral ht₀ (ae_of_all _ (trimProfile_nonneg E t)) ht₁ hm'
  refine ⟨f,hf,fun x hx => by simp [f,trimProfile,hx],?_⟩
  obtain ⟨hc,hc'⟩ := integrable_trimCharge_and_integral_trimCharge_eq hE hu.2.2.1 hj
  have hc₀ : Measurable (trimCharge E u d) :=
    hd.add (measurable_const.mul (hu.1.indicator hE.compl))
  have hb := h.ae_abs_smoothProfile_le_smoothProfile ht hi ht₀ ht₁ hc₀ hc (by
    filter_upwards [hu.2.1,ht'] with x hx hx'
    exact (trimProfile_bounds E hx hx'.1 hx'.2).1)
  have hscale (y : Y) : m*smoothProfile μ k f y = smoothProfile μ k (trimProfile E t) y := by
    rw [← smoothProfile_scale_eq]
    exact congrArg (fun v => smoothProfile μ k v y)
      (funext fun x => mul_div_cancel₀ _ hm'.ne')
  rw [add_assoc,← hc',← h.integral_smoothProfile_eq_integral hc₀ hc]
  refine hp.signed_approximation_le (t := smoothProfile μ k t) (h.isUnitDensity_smoothProfile hf)
      hm'.le he
    (h.integrable_joint hc₀ hc).integral_prod_right ?_
  filter_upwards [ha,hb] with y hy hy'
  rw [hscale]
  exact ⟨hy.1,hy',hy.2.1,fun hz => by linarith [hy.2.2 hz,(abs_le.mp hy').1]⟩

end NonparametricBayes

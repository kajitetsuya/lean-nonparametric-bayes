/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ProtectedMass
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Expected mass under arbitrary adaptive changes
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2, PDF pp. 7 and 11. Only the clean marginal
is fixed. The tail can be a different measurable parameter set
for each realization of all clean and auxiliary variables.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

variable {Ω X Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P]
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {ν : Measure Ω} {x : Ω → X}

def average (prior : Measure Θ) (g : X → Θ → ℝ≥0∞) (z : X) := ∫⁻ θ, g z θ ∂prior

theorem lintegral_average_le {g : X → Θ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) {c : ℝ≥0∞}
    (h : ∀ θ, (∫⁻ z, g z θ ∂P) ≤ c)
    (prior : Measure Θ) [IsProbabilityMeasure prior] :
    (∫⁻ z, average prior g z ∂P) ≤ c := by
  unfold average
  rw [lintegral_lintegral_swap hg.aemeasurable]
  exact (lintegral_mono h).trans_eq (by simp)

theorem envelope_mean_le (hx : MeasurePreserving x ν P)
    {f g : X → Θ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    {a b : ℝ≥0∞} (hu : ∀ θ, (∫⁻ z, f z θ ∂P) ≤ a)
    (hv : ∀ θ, (∫⁻ z, g z θ ∂P) ≤ b)
    {S : Set X} (hs : MeasurableSet S)
    {r : Ω → ℝ≥0∞} (hr : ∀ ω, r ω ≤ 1)
    {t : ℝ} (h : ∀ᵐ ω ∂ν, x ω ∈ S →
      r ω ≤ price t*(average prior f (x ω)+average prior g (x ω))) :
    (∫⁻ ω, r ω ∂ν) ≤ P Sᶜ+price t*(a+b) := by
  let H := fun z => Sᶜ.indicator (1 : X → ℝ≥0∞) z +
    price t*(average prior f z+average prior g z)
  have hF : Measurable (average prior f) := hf.lintegral_prod_right
  have hG : Measurable (average prior g) := hg.lintegral_prod_right
  have hi : Measurable (Sᶜ.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hs.compl
  have hm : Measurable H := hi.add (measurable_const.mul (hF.add hG))
  refine le_trans (lintegral_mono_ae (g := fun ω => H (x ω)) ?_) ?_
  · filter_upwards [h] with ω hω
    unfold H
    by_cases he : x ω ∈ S
    · exact (hω he).trans le_add_self
    rw [indicator_of_mem (show x ω ∈ Sᶜ from he),Pi.one_apply]
    exact (hr ω).trans le_self_add
  rw [hx.lintegral_comp hm]
  unfold H
  rw [lintegral_add_left hi,lintegral_indicator_one hs.compl,
    lintegral_const_mul' _ _ (price_ne_top _),lintegral_add_left hF]
  exact add_le_add le_rfl (mul_le_mul' le_rfl
    (add_le_add (lintegral_average_le hf hu _) (lintegral_average_le hg hv _)))

theorem contaminated_mass_le (hx : MeasurePreserving x ν P)
    {f g : X → Θ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    {a b : ℝ≥0∞} (hu : ∀ θ, (∫⁻ z, f z θ ∂P) ≤ a)
    (hv : ∀ θ, (∫⁻ z, g z θ ∂P) ≤ b)
    {S : Set X} (hs : MeasurableSet S)
    {A : Ω → Set Θ} (ha : ∀ ω, MeasurableSet (A ω))
    {W : Set Θ} (hw : MeasurableSet W) {t : ℝ} (hm : price t ≤ prior W)
    {w : Ω → Θ → ℝ≥0∞}
    (h : ∀ᵐ ω ∂ν, x ω ∈ S → Measurable (w ω) ∧ (∫⁻ θ, w ω θ ∂prior) < ∞ ∧
      (∀ θ ∈ W, price (3*t) ≤ w ω θ+price (5*t)*g (x ω) θ) ∧
      ∀ θ ∈ A ω, w ω θ ≤ price (5*t)*f (x ω) θ) :
    (∫⁻ ω, weightedUpdate prior (w ω) prior (A ω) ∂ν) ≤ P Sᶜ + price t*(a+b) := by
  refine envelope_mean_le (prior := prior) hx hf hg hu hv hs (fun _ => prob_le_one) ?_
  filter_upwards [h] with ω hω hS
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hω hS
  exact measure_weightedUpdate_le_price h₁ h₂ hw hm h₃ (ha ω) h₄

end NonparametricBayes.RobustRegression

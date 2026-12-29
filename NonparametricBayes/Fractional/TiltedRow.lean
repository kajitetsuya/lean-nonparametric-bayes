/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.MisspecifiedRisk

/-! # Row hypotheses for misspecified likelihood ratios
GV (2017), Theorem 8.36, p. 220. A row may change its reference,
truth, prior, sieve, and loss. The mean log budget u is a squared
radius. The testing radius r is in distance units.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

theorem repeatedWeight_mean_eq {P : Measure X} [IsProbabilityMeasure P]
    {q : Θ → X → ℝ} (hm : Measurable (Function.uncurry q)) (hn : ∀ θ x, 0 ≤ q θ x)
    (θ : Θ) (n : ℕ) :
    (∫⁻ x, repeatedWeight q n x θ ∂sampleLaw P n) =
      (∫⁻ x, ENNReal.ofReal (q θ x) ∂P)^n := by
  have hf : Measurable (q θ) := hm.comp measurable_prodMk_left
  have he (x : Fin n → X) : repeatedWeight q n x θ = ∏ i, ENNReal.ofReal (q θ (x i)) :=
    ENNReal.ofReal_prod_of_nonneg fun _ _ => hn _ _
  simp_rw [he]
  rw [lintegral_pi_prod (P := fun _ : Fin n => P)
    (f := fun _ x => ENNReal.ofReal (q θ x)) (fun _ => hf.ennreal_ofReal)]
  simp

/-- The hypotheses of misspecified contraction for one sample size, stated through likelihood
ratios `q θ`. They cover integrability, testing cells, prior mass, and the mass outside the sieve
`S`. -/
def TiltedRow (P : Measure X) (π : Measure Θ) (q : Θ → X → ℝ) (n : ℕ)
    (W S : Set Θ) (d : Θ → ℝ) (u r : ℝ) (δ : ℝ≥0∞) (J : ℕ)
    [IsProbabilityMeasure P] : Prop :=
  0 < r ∧ 0 ≤ u ∧ u ≤ r^2 ∧ 1 ≤ n*u ∧
  MeasurableSet W ∧ π W ≠ 0 ∧
  (∀ᵐ x ∂sampleLaw P n, (∫⁻ θ, repeatedWeight q n x θ ∂π) < ∞) ∧
  (∀ θ, Integrable (q θ) P) ∧ (∀ θ x, 0 ≤ q θ x) ∧
  (∀ θ ∈ W, LogComparator P (q θ) u) ∧
  (∀ s ≥ r, HasPowerCells P q (openBand S d s) (n*r^2) s) ∧
  (∀ j : ℕ, J ≤ j → π (band S d (j*r)) ≤ π W * ENNReal.ofReal (Real.exp (n*u*j^2/8))) ∧
  (∫⁻ θ in Sᶜ, (∫⁻ x, ENNReal.ofReal (q θ x) ∂P)^n ∂π) ≤
    layerDecay (2*(n*u)) * π W * δ

end NonparametricBayes

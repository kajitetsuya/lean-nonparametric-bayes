/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.RelativePosterior
public import NonparametricBayes.Fractional.RelativeMass

/-! # Density hypotheses for contraction around any reference
GV (2017), (8.46)–(8.50), p. 220. No optimality of the reference
or membership in the family is required.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {p : Θ → X → ℝ} {r : X → ℝ} {n : ℕ}

/-- The hypotheses of the contraction bound for one sample size, stated through densities `p θ`
and any reference density `r`. They cover domination, testing cells, prior mass, and the mass
outside the sieve `S`. -/
def DensityRow (P μ : Measure X) (π : Measure Θ) (p : Θ → X → ℝ) (r : X → ℝ)
    (n : ℕ) (Q : Θ → Measure X) (K : Kernel Θ (Fin n → X))
    (W S : Set Θ) (d : Θ → ℝ) (u t : ℝ) (δ : ℝ≥0∞) (J : ℕ) : Prop :=
  let q := relativeWeight p r
  P ≪ μ ∧ (∀ x, 0 ≤ r x) ∧ (∀ᵐ x ∂P, 0 < r x) ∧ (∀ θ x, 0 ≤ p θ x) ∧
  (∀ᵐ θ ∂π, Q θ = μ.withDensity (fun x => ENNReal.ofReal (p θ x))) ∧
  (∀ᵐ θ ∂π, K θ = sampleLaw (Q θ) n) ∧
  0 < t ∧ 0 ≤ u ∧ u ≤ t^2 ∧ 1 ≤ n*u ∧
  MeasurableSet W ∧ π W ≠ 0 ∧
  (∀ θ, Integrable (q θ) P) ∧
  (∀ θ ∈ W, LogComparator P (q θ) u) ∧
  (∀ s ≥ t, HasPowerCells P q (openBand S d s) (n*t^2) s) ∧
  (∀ j : ℕ, J ≤ j → π (band S d (j*t)) ≤ π W * ENNReal.ofReal (Real.exp (n*u*j^2/8))) ∧
  (∫⁻ θ in Sᶜ, (∫⁻ x, ENNReal.ofReal (q θ x) ∂P)^n ∂π) ≤
    layerDecay (2*(n*u)) * π W * δ

theorem DensityRow.transfer [IsProbabilityMeasure P] [SigmaFinite μ]
    {Q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (Q θ)]
    {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R]
    [MeasurableSpace.CountableOrCountablyGenerated (Fin n → X) Θ]
    {W S : Set Θ} {d : Θ → ℝ} {u t : ℝ} {δ : ℝ≥0∞} {J : ℕ}
    (h : DensityRow P μ π p r n Q K W S d u t δ J)
    (hp : Measurable (Function.uncurry p)) (hr : Measurable r)
    (hR : IsPosterior π K R) :
    TiltedRow P π (relativeWeight p r) n W S d u t δ J ∧
      R =ᵐ[sampleLaw P n] updateKernel π (repeatedWeight (relativeWeight p r) n)
        (repeatedWeight_measurable (relativeWeight_measurable hp hr) n) R := by
  obtain ⟨ha,hn,hx,hp',hd,hk,ht,hu,hut,hi,hw,hw',hint,hc,htest,hband,hoff⟩ := h
  refine ⟨⟨ht,hu,hut,hi,hw,hw',ae_lintegral_repeatedWeight_lt_top ha hp hp' ?_ hx n,
    hint,fun θ x => div_nonneg (hp' θ x) (hn x),hc,htest,hband,hoff⟩,
    hR.relative_ae ha hp hp' hd hk hr hx hw' hc⟩
  filter_upwards [hd] with θ hθ
  have he := measure_univ (μ := Q θ)
  rw [hθ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at he
  exact he.le

end NonparametricBayes

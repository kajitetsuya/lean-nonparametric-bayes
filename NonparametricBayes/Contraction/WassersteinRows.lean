/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.WassersteinRates

/-! # Posterior contraction in the Wasserstein distance along any filter
A generalization of `WassersteinRates.contraction_rate`, with the same source. The truth and the sample may change along any filter.
The posterior is any kernel with the stated bound on the expected risk, and it does not have to be a Markov kernel.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.WassersteinRates

open TransportDistance GroupedPosterior

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {p : ℝ}

/-- A bound on the expected risk is a contraction rate along any filter. -/
theorem contraction_rows (ht : TotallyBounded (univ : Set X)) {C : ℝ≥0∞} (hC : ∀ x y : X, edist x y ≤ C) (hC' : C ≠ ⊤) (hp : 1 ≤ p)
    {A : Type*} {l : Filter A} {J : A → Type*} [∀ i, Fintype (J i)] {P : ∀ i, Measure (J i → X)} (p₀ : A → ProbabilityMeasure X)
    {K : ∀ i, Kernel (J i → X) (ProbabilityMeasure X)} {ε M : A → ℝ≥0∞} (hε : ∀ᶠ i in l, ε i ≠ 0 ∧ ε i ≠ ⊤)
    (h : ∀ᶠ i in l, ∫⁻ x, risk p (K i x) (p₀ i) ∂P i ≤ ε i) (hM : Tendsto M l (𝓝 ⊤)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    Tendsto (fun i => P i {x | η ≤ K i x {q | M i*ε i ≤ cost p q (p₀ i)}}) l (𝓝 0) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hη' : η^(1/p) ≠ 0 := fun h₀ => hη ((ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).mp h₀)
  have h₁ : Tendsto (fun i => (M i*η^(1/p))⁻¹) l (𝓝 0) := by
    have h₂ := (ENNReal.Tendsto.mul_const (b := η^(1/p)) hM (Or.inl ENNReal.top_ne_zero)).inv
    rwa [ENNReal.top_mul hη',ENNReal.inv_top] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => zero_le) ?_
  filter_upwards [hε,h] with i he hi
  refine ENNReal.le_inv_iff_mul_le.mpr ((ENNReal.mul_le_mul_iff_left he.1 he.2).mp ?_)
  rw [one_mul]
  refine le_trans (le_of_eq ?_)
      ((rpow_le_lintegral_risk ht hC hC' hp (p₀ i) (P i) (M i*ε i) η).trans hi)
  ring

end NonparametricBayes.WassersteinRates

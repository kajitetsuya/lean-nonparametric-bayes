/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ComponentRisk
public import NonparametricBayes.Selection.AdaptiveBudget

/-! # Adaptive contraction for countable mixtures
GV (2017), Theorem 10.3 and Remark 10.4, pp. 273–276.
The priors are measures already multiplied by their model
weights. Entropy, testing, and prior growth can have different
exponents in each model. The experiment need not be iid.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X I : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} {K : Kernel Θ X} {prior : Measure Θ}

def AdaptiveLayers (P : Measure X) (K : Kernel Θ X) (prior : Measure Θ)
    (A W : Set Θ) (ν : I → Measure Θ) (B : I → Set Θ)
    (U : I → ℕ → Set Θ) (m E T L : I → ℝ) (t r : ℝ) :=
  prior = Measure.sum ν ∧
  (∀ i, MeasurableSet (B i)) ∧ (∀ i j, MeasurableSet (U i j)) ∧
  (∀ i, A ⊆ B i ∪ ⋃ j, U i j) ∧
  (∀ i, 0 < m i) ∧ (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal (exp t) ∧
  (∀ i, 0 ≤ E i ∧ 0 ≤ L i ∧ E i+t+2*r ≤ T i ∧ 3*t+2*r ≤ T i-2*L i) ∧
  (∀ i j, ν i (U i j) ≤ prior W * ENNReal.ofReal ((m i)^2*exp (L i*(stepFactor (j+1))^2))) ∧
  ∀ i j, ∃ N : ℕ, (N:ℝ) ≤ exp (E i) ∧
    Testable P K (U i j)
      (N * ENNReal.ofReal (m i*exp (-T i*(stepFactor j)^2)))
      (ENNReal.ofReal ((m i)⁻¹*exp (-T i*(stepFactor j)^2)))

def adaptiveRisk (t r : ℝ) (w u : ℝ≥0∞) :=
  layerSeries r + ENNReal.ofReal (2/t) + ((witnessBudget t w)⁻¹*u + 2*layerSeries r)

variable [Countable I] [IsProbabilityMeasure P] [IsMarkovKernel K] [IsFiniteMeasure prior]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.risk_adaptive_le (hR : IsPosterior prior K R) {A W : Set Θ}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hw : 0 < prior W)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hKL : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal t)
    {ν : I → Measure Θ} {B : I → Set Θ} {U : I → ℕ → Set Θ} {m E T L : I → ℝ}
    (h : AdaptiveLayers P K prior A W ν B U m E T L t r) :
    (∫⁻ x, R x A ∂P) ≤ adaptiveRisk t r (prior W) (∑' i, ν i (B i)) := by
  obtain ⟨hprior,hB,hU,hc,hm,hs,hE,hp,hT⟩ := h
  choose N hN htest using hT
  have hz := witnessBudget_ne_zero hw (measure_ne_top _ _) t
  have hf : witnessBudget t (prior W) ≠ ∞ := by unfold witnessBudget; finiteness
  have he := hR.risk_model_layers_le hprior hA (measurable_ratio P K).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind P K prior) hz hf hB U hU hc htest
      (tsum_normalizedCost_le_one hm hs)
    (fun i j => ofReal_le_normalizedCost (hm i) ht.le hr (hE i).1 (hE i).2.2.1 (hN i j) j)
    (fun i j => ofReal_le_witnessBudget (hm i) ht.le hr (hE i).2.1 (hE i).2.2.2 (measure_ne_top _ _)
      j (hp i j))
  exact he.trans (add_le_add (add_le_add le_rfl (evidence_half_mass_le hW hw ht hKL)) le_rfl)

theorem tendsto_adaptiveRisk {ι : Type*} {l : Filter ι} {t r : ι → ℝ} {w u : ι → ℝ≥0∞}
    (ht : Tendsto t l atTop) (hr : Tendsto r l atTop)
    (hu : Tendsto (fun i => (witnessBudget (t i) (w i))⁻¹ * u i) l (𝓝 0)) :
    Tendsto (fun i => adaptiveRisk (t i) (r i) (w i) (u i)) l (𝓝 0) := by
  have hh := layerSeries_tendsto hr
  have h₁ : Tendsto (fun i => ENNReal.ofReal (2/t i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht)
  have h₂ := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
    (Or.inl (by norm_num)) hh (Or.inr (by finiteness))
  simpa only [adaptiveRisk,mul_zero,zero_add] using (hh.add h₁).add (hu.add h₂)

end NonparametricBayes

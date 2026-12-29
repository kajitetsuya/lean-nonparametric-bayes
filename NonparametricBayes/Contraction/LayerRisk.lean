/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.GeometricRisk
public import NonparametricBayes.Selection.LayerBudget

/-! # Local prior ratios and posterior risk
GV (2017), Theorem 8.11, pp. 200–202. A single witness pays for the
tested alternative. The sieve complement can have its own evidence argument.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace X]

/-- The local test budget grows quadratically with the shell number. -/
def LayerTests (P : Measure X) (Q : Θ → Measure X) (U : ℕ → Set Θ) (t : ℝ) : Prop :=
  ∀ k, ∃ N : ℕ, (N : ℝ) ≤ Real.exp t ∧
    Testable P Q (U k) (N * ENNReal.ofReal (Real.exp (-6*t*((k:ℝ)+1)^2)))
      (ENNReal.ofReal (Real.exp (-6*t*((k:ℝ)+1)^2)))

theorem layerTests_of_net {Y : Type*} {P : Measure X} {Q : Θ → Measure X}
    {U : ℕ → Set Θ} {t : ℝ} (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ) (r : ℕ → ℝ)
    (htri : ∀ k, ∀ y, ∀ x ∈ U k, ∀ z ∈ U k, e x z ≤ u y x + u y z)
    (hc : ∀ k, ∃ C : Finset Y, (C.card : ℝ) ≤ Real.exp t ∧ StrictNet (U k) u (r k/2) C)
    (hl : ∀ k, ∀ x ∈ U k, Testable P Q {z | z ∈ U k ∧ e x z < r k}
      (ENNReal.ofReal (Real.exp (-6*t*((k:ℝ)+1)^2)))
      (ENNReal.ofReal (Real.exp (-6*t*((k:ℝ)+1)^2)))) :
    LayerTests P Q U t := by
  intro k
  obtain ⟨C,hN,hn⟩ := hc k
  exact ⟨C.card,hN,testable_of_external_net le_rfl hn (fun y _ => htri k y) (hl k)⟩

variable [MeasurableSpace Θ] [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

/-- Arbitrarily small positive witness mass is allowed. Only local layer
mass ratios enter the proof. -/
theorem IsPosterior.risk_layers_le (hR : IsPosterior π K R) {A W : Set Θ}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hw : 0 < π W)
    {t : ℝ} (ht : 0 < t)
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal t)
    {U : ℕ → Set Θ} (hU : ∀ k, MeasurableSet (U k)) (hc : A ⊆ ⋃ k, U k)
    (hl : LayerTests P K U t)
    (hp : ∀ k, π (U k) ≤ π W * ENNReal.ofReal (Real.exp (3*t*((k:ℝ)+1)^2))) :
    (∫⁻ x, R x A ∂P) ≤ layerSeries t + ENNReal.ofReal (2/t) + 2 * layerSeries t := by
  unfold LayerTests at hl
  choose N hN htest using hl
  let z := ENNReal.ofReal (Real.exp (-(t+t))) * ENNReal.ofReal ((π W).toReal / 2)
  have hz : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (half_pos (ENNReal.toReal_pos hw.ne' (measure_ne_top _ _)))).ne'
  have he := hR.risk_geometric_le hA MeasurableSet.empty (measurable_ratio P K).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind P K π) hz (by unfold z; finiteness) U hU
    (hc.trans subset_union_right) htest (fun k => layer_size_le ht (hN k))
    (fun k => layer_miss_le ht (measure_ne_top _ _) (hp k))
  rw [measure_empty, mul_zero, zero_add] at he
  exact he.trans (add_le_add (add_le_add le_rfl (evidence_half_mass_le hW hw ht hm)) le_rfl)

end NonparametricBayes

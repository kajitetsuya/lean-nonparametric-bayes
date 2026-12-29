/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.WeightedRisk

/-! # Finite-sample contraction on weighted layers
GV (2017), Theorem 8.36, pp. 220–221. The testing measures may
have arbitrary mass. Off-sieve behavior is handled independently.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {w : X → Θ → ℝ≥0∞}

theorem lintegral_measure_updateKernel_le_layerSeries (hw : Measurable (Function.uncurry w))
    (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    {A W : Set Θ} (ha : MeasurableSet A) (hW : MeasurableSet W) (hp : π W ≠ 0)
    {t v : ℝ} (ht : 0 < t) (hv : v ≤ t)
    (hm : ∀ θ ∈ W, LogWeightBudget P (fun x => w x θ) v (ENNReal.ofReal v))
    (U : ℕ → Set Θ) (hu : ∀ j, MeasurableSet (U j)) (hc : A ⊆ ⋃ j, U j)
    (h : ∀ j : ℕ, ∃ α β : ℝ≥0∞,
      Testable P (fun θ => P.withDensity (fun x => w x θ)) (U j) α β ∧
      α ≤ layerDecay t ^ (j+1) ∧
      β * π (U j) ≤ π W * layerDecay (3*t*((j:ℝ)+1)^2)) :
    (∫⁻ x, updateKernel π w hw F x A ∂P) ≤ layerSeries t + ENNReal.ofReal (1/t) +
      layerSeries t := by
  choose α β htest h1 h2 using h
  let z := layerDecay (t+t) * π W
  have hz : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp
  have hzt : z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine (weighted_countable_risk_le hw F hf ha hz U hu hc htest).trans
    (add_le_add (add_le_add ?_ ?_) ?_)
  · exact (tsum_le_tsum h1).trans_eq (ENNReal.tsum_geometric_add_one _)
  · have hi : ∀ θ ∈ W, LogWeightBudget P (fun x => w x θ) t (ENNReal.ofReal t) := by
      intro θ hθ
      obtain ⟨f,b,hf',hb,he,hg⟩ := hm θ hθ
      exact ⟨f,b,hf',hb.trans hv,he,hg.trans (ENNReal.ofReal_le_ofReal hv)⟩
    refine (log_weight_evidence_le hw hW hp ht hi).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
    congr 1
    field_simp
  have hh (j : ℕ) : β j * π (U j) ≤ z * layerDecay t^(j+1) := by
    refine (h2 j).trans ((mul_le_mul' le_rfl (band_miss_decay_le ht j)).trans_eq ?_)
    unfold z
    ac_rfl
  refine (mul_le_mul' le_rfl (tsum_le_tsum hh)).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one,← mul_assoc,
    ENNReal.inv_mul_cancel hz hzt,one_mul]
  rfl

theorem lintegral_measure_updateKernel_le_one (hw : Measurable (Function.uncurry w))
    (F : Kernel X Θ) [IsMarkovKernel F]
    (hf : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    {A W : Set Θ} (ha : MeasurableSet A) (hW : MeasurableSet W) (hp : π W ≠ 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hm : ∀ θ ∈ W, LogWeightBudget P (fun x => w x θ) v (ENNReal.ofReal v))
    {δ : ℝ≥0∞} (h : (∫⁻ θ in A, ∫⁻ x, w x θ ∂P ∂π) ≤ layerDecay (2*v)*π W*δ)
    {L : ℝ} (hl : 1 ≤ L) :
    (∫⁻ x, updateKernel π w hw F x A ∂P) ≤
      ENNReal.ofReal (1/L) + ENNReal.ofReal (Real.exp L)*δ := by
  have hL : 0 < L := by linarith
  let z := layerDecay (v+(v+L)) * π W
  have hz : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp
  have hzt : z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine (weighted_residual_risk_le hw F hf ha hz).trans (add_le_add ?_ ?_)
  · refine (log_weight_evidence_le hw hW hp (add_pos_of_nonneg_of_pos hv hL) hm).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < (v+L)^2)]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ (by positivity) hL).mpr (by nlinarith))
  have he : layerDecay (2*v) * π W * δ = z * (ENNReal.ofReal (Real.exp L)*δ) := by
    unfold z layerDecay
    rw [← mul_assoc, mul_right_comm _ (π W) (ENNReal.ofReal (Real.exp L)),← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, show -(v+(v+L))+L = -(2*v) by ring]
  refine (mul_le_mul' le_rfl (h.trans_eq he)).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel hz hzt,one_mul]

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.RefinedContraction
public import NonparametricBayes.Contraction.KLEvidence

/-! # Refined contraction with a KL-only main witness
GV (2017), Theorem 8.11(i), pp. 200–202. The main witness requires
no variance bound. Either residual criterion from RemainingMass may
be used independently, even with an unrelated radius.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.risk_layers_kl_le (hR : IsPosterior π K R) {A W : Set Θ}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hw : 0 < π W)
    {v t : ℝ} (ht : 0 < t)
    (hm : ∀ θ ∈ W, FiniteKL P (K θ) ∧ (kl P (K θ)).toReal ≤ v)
    {U : ℕ → Set Θ} (hU : ∀ k, MeasurableSet (U k)) (hc : A ⊆ ⋃ k, U k)
    (hl : LayerTests P K U t)
    (hp : ∀ k, π (U k) ≤ π W * ENNReal.ofReal (Real.exp (3*t*((k:ℝ)+1)^2))) :
    (∫⁻ x, R x A ∂P) ≤ layerSeries t + ENNReal.ofReal ((v+1)/(t+t)) +
      2 * layerSeries t := by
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
  refine he.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [ENNReal.ofReal_div_of_pos (add_pos ht ht)]
  apply le_trans _ (measure_lintegral_lt_le_of_kl (π := π) (measurable_ratio P K) hW
    (fun θ _ => ratio_ae _ _ θ) (add_pos ht ht) hm)
  apply measure_mono
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  unfold z at hx
  apply lt_of_lt_of_le hx
  exact mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal
    (half_le_self ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le)

theorem tendsto_layerScale_kl_error {ι : Type*} {l : Filter ι}
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) {m : ι → ℕ} (hm : Tendsto m l atTop)
    {v : ι → ℝ} (hv : ∀ᶠ i in l, b ≤ v i) :
    Tendsto (fun i => ENNReal.ofReal ((v i+1) /
      (layerScale c (v i) (m i) + layerScale c (v i) (m i)))) l (𝓝 0) := by
  let t := fun i => layerScale c (v i) (m i)
  have ht : Tendsto t l atTop := (layerScale_tendsto hc hb hm hv).1
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (layerScale_tendsto (v := fun _ => 1) hc zero_lt_one hm (.of_forall fun _ => le_rfl)).1)
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  have h₃ := (h₁.add h₂).div_const 2
  simp only [zero_add, zero_div] at h₃
  have hh : Tendsto (fun i => (v i+1)/(t i+t i)) l (𝓝 0) := by
    apply h₃.congr'
    filter_upwards [hv,hm.eventually (eventually_gt_atTop 0)] with i hi he
    have hp := hb.trans_le hi
    unfold t layerScale
    field_simp
    ring
  simpa using ENNReal.tendsto_ofReal hh

end NonparametricBayes

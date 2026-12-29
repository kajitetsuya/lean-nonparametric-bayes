/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveSelection
public import NonparametricBayes.Contraction.KLEvidence

/-! # Model selection with bounded oracle information
GV (2017), Theorem 10.7, pp. 277–278, and Theorem 10.25,
p. 301. A common information budget does not have to diverge.
Choose a large fixed evidence slack first and then let the
experiment grow at that slack.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem IsPosterior.risk_oracle_le {Θ X I : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Countable I] [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K]
    {π : Measure Θ} [IsFiniteMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {A W : Set Θ}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hw : 0 < π W)
    {t : ℝ} (ht : 0 < t)
    (hKL : ∀ θ ∈ W, FiniteKL P (K θ) ∧ (kl P (K θ)).toReal ≤ 1)
    {ν : I → Measure Θ} {B : I → Set Θ} {U : I → ℕ → Set Θ} {m E T L : I → ℝ}
    (h : AdaptiveLayers P K π A W ν B U m E T L t t) :
    (∫⁻ x, R x A ∂P) ≤ adaptiveRisk t t (π W) (∑' i, ν i (B i)) := by
  obtain ⟨hπ,hB,hU,hc,hm,hs,hE,hp,hT⟩ := h
  choose N hN htest using hT
  have hz := witnessBudget_ne_zero hw (measure_ne_top _ _) t
  have hf : witnessBudget t (π W) ≠ ∞ := by unfold witnessBudget;finiteness
  have he := hR.risk_model_layers_le hπ hA (measurable_ratio P K).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind P K π) hz hf hB U hU hc htest
      (tsum_normalizedCost_le_one hm hs)
    (fun i j => ofReal_le_normalizedCost (hm i) ht.le ht.le (hE i).1 (hE i).2.2.1 (hN i j) j)
    (fun i j => ofReal_le_witnessBudget (hm i) ht.le ht.le (hE i).2.1 (hE i).2.2.2
      (measure_ne_top _ _)
      j (hp i j))
  refine he.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have hi := measure_lintegral_lt_le_of_kl (π := π) (measurable_ratio P K) hW
    (fun θ _ => ratio_ae _ _ θ) (add_pos ht ht) hKL
  rw [← ENNReal.ofReal_div_of_pos (add_pos ht ht)] at hi
  refine (measure_mono ?_).trans (hi.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    exact lt_of_lt_of_le hx (mul_le_mul' le_rfl
      ((ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le))
  rw [one_add_one_eq_two]
  exact div_le_div_of_nonneg_left (by norm_num) ht (le_add_of_nonneg_right ht.le)

def boundedOracleCost (t : ℝ) :=
  layerSeries t + ENNReal.ofReal (2/t) + (ENNReal.ofReal (1/t) + 2*layerSeries t)

theorem tendsto_boundedOracleCost : Tendsto boundedOracleCost atTop (𝓝 0) := by
  have he (a : ℝ) : Tendsto (fun t : ℝ => ENNReal.ofReal (a/t)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
  have hh := layerSeries_tendsto (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have ht := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
    (Or.inl (by norm_num)) hh (Or.inr (by finiteness))
  unfold boundedOracleCost
  simpa only [mul_zero,zero_add] using (hh.add (he 2)).add ((he 1).add ht)

theorem tendsto_oracle_selection {ι : Type*} {l : Filter ι}
    {X Θ I : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, Countable (I i)] [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {A W : ∀ i, Set (Θ i)} (hA : ∀ i, MeasurableSet (A i))
    (hw : ∀ᶠ i in l, MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      ∀ θ ∈ W i, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ 1)
    (h : ∀ᶠ t : ℝ in atTop, ∀ᶠ i in l, ∃ (ν : I i → Measure (Θ i))
      (B : I i → Set (Θ i)) (U : I i → ℕ → Set (Θ i))
      (m E T L : I i → ℝ), AdaptiveLayers (P i) (K i) (π i) (A i) (W i) ν B U m E T L t t ∧
      (witnessBudget t (π i (W i)))⁻¹*(∑' j, ν j (B j)) ≤ ENNReal.ofReal (1/t)) :
    Tendsto (fun i => ∫⁻ x, R i x (A i) ∂P i) l (𝓝 0) ∧ Rejects l P R A := by
  suffices h' : Tendsto (fun i => ∫⁻ x, R i x (A i) ∂P i) l (𝓝 0) from
    ⟨h',rejects_of_mean hA h'⟩
  refine tendsto_order.mpr ⟨fun u hu => (not_lt_of_ge bot_le hu).elim,?_⟩
  intro u hu
  obtain ⟨t,ht,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.and (tendsto_boundedOracleCost.eventually (gt_mem_nhds hu)))).exists
  filter_upwards [hw,h₁] with i hi hs
  obtain ⟨ν,B,U,m,E,T,L,hc,hr⟩ := hs
  exact lt_of_le_of_lt (((hR i).risk_oracle_le (hA i) hi.1 hi.2.1 ht hi.2.2 hc).trans
    (add_le_add le_rfl (add_le_add hr le_rfl))) h₂

end NonparametricBayes

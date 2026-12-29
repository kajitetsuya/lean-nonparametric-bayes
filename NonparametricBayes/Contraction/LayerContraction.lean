/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LayerRisk
public import NonparametricBayes.Contraction.Limit

/-! # Contraction by local layers with a separate residual argument
GV (2017), Theorem 8.11, pp. 200–202. No divergence of the information
at the uninflated rate is required. Each diverging multiplier may use its
own budget, residual sets, prior witnesses, and covers.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)}

theorem Rejects.union {A B : ∀ i, Set (Θ i)} (ha : Rejects l P R A) (hb : Rejects l P R B) :
    Rejects l P R (fun i => A i ∪ B i) := by
  intro δ hd ht
  let z := ENNReal.ofReal (δ.toReal/2)
  have hp := ENNReal.toReal_pos hd.ne' ht.ne
  have hz : 0 < z := ENNReal.ofReal_pos.mpr (half_pos hp)
  have hsum : z+z = δ := by
    unfold z
    rw [← ENNReal.ofReal_add (half_pos hp).le (half_pos hp).le, add_halves,
      ENNReal.ofReal_toReal ht.ne]
  have hh := (ha z hz ENNReal.ofReal_lt_top).add (hb z hz ENNReal.ofReal_lt_top)
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) (.of_forall fun i => ?_)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  by_contra h
  have hm := not_or.mp h
  have hs := ENNReal.add_lt_add (lt_of_not_ge hm.1) (lt_of_not_ge hm.2)
  exact (hs.trans_eq hsum).not_ge (le_trans hx (measure_union_le _ _))

variable [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsMarkovKernel (R i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]

/-- Reject an alternative with a countable local cover even when the
prior of the witness has no global exponential lower bound. -/
theorem rejects_of_layers (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {A : ∀ i, Set (Θ i)} (hA : ∀ i, MeasurableSet (A i))
    {t : ι → ℝ} (ht : Tendsto t l atTop)
    (h : ∀ᶠ i in l, ∃ (W : Set (Θ i)) (U : ℕ → Set (Θ i)),
      MeasurableSet W ∧ 0 < π i W ∧
      (∀ θ ∈ W, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) 2 hf ≤ ENNReal.ofReal (t i)) ∧
      (∀ k, MeasurableSet (U k)) ∧ (A i ⊆ ⋃ k, U k) ∧ LayerTests (P i) (K i) U (t i) ∧
      ∀ k, π i (U k) ≤ π i W * ENNReal.ofReal (Real.exp (3*t i*((k:ℝ)+1)^2))) :
    Rejects l P R A := by
  have hh := layerSeries_tendsto ht
  have h₁ : Tendsto (fun i => ENNReal.ofReal (2/t i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht)
  have h₂ := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
    (Or.inl (by norm_num)) hh (Or.inr (by finiteness))
  have hl := (hh.add h₁).add h₂
  rw [mul_zero, zero_add, zero_add] at hl
  apply rejects_of_mean hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h, ht.eventually (eventually_gt_atTop 0)] with i hi hti
  obtain ⟨W,U,hW,hw,hm,hU,hc,hT,hp⟩ := hi
  exact (hR i).risk_layers_le (hA i) hW hw hti hm hU hc hT hp

end NonparametricBayes

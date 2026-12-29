/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Transferring uniform random envelopes through coordinate limits
Castillo (2017), Theorem 3, pp. 2080–2081. Index sets are arbitrary.
This step works with outer measures of the exceptional sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → I → ℝ} {G : Ω → I → ℝ} {r : I → ℝ}

def EnvelopeTight (μ : Measure Ω) (X : ℕ → Ω → I → ℝ) (r : I → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ n, 0 < n →
    μ {ω | ∃ i, K*r i < |X n ω i|} ≤ δ

theorem measure_le_of_eventually_mem {A : Set Ω} {B : ℕ → Set Ω} {δ : ℝ≥0∞}
    (h : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᶠ n in atTop, ω ∈ B n)
    (hb : ∀ n, 0 < n → μ (B n) ≤ δ) : μ A ≤ δ := by
  let S := fun k : ℕ => {ω | ∀ n ≥ k, ω ∈ B n}
  have hm : Monotone S := fun _ _ hle _ hx n hn => hx n (hle.trans hn)
  have he : A ≤ᵐ[μ] ⋃ k, S k := by
    filter_upwards [h] with ω hw hx
    exact mem_iUnion.mpr (eventually_atTop.1 (hw hx))
  apply (measure_mono_ae he).trans
  apply le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ) hm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact (measure_mono (show S k ⊆ B k from fun _ hx => hx k le_rfl)).trans (hb k hk)

theorem EnvelopeTight.exists_transfer (hX : EnvelopeTight μ X r)
    (ht : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => X n ω i) atTop (𝓝 (G ω i)))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ (∀ n, 0 < n → μ {ω | ∃ i, K*r i < |X n ω i|} ≤ δ) ∧
      μ {ω | ∃ i, K*r i < |G ω i|} ≤ δ := by
  obtain ⟨K,hK,hb⟩ := hX δ hδ
  refine ⟨K,hK,hb,measure_le_of_eventually_mem ?_ hb⟩
  filter_upwards [ht] with ω hw
  rintro ⟨i,hi⟩
  filter_upwards [(hw i).abs.eventually (lt_mem_nhds hi)] with n hn
  exact ⟨i,hn⟩

theorem exists_envelope {Y : Ω → I → ℝ}
    (hY : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧ μ {ω | ∃ i, K*r i < |Y ω i|} ≤ δ) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 < K ∧ ∀ i, |Y ω i| ≤ K*r i := by
  rw [ae_iff]
  by_contra he
  obtain ⟨δ,hδ,hu⟩ := exists_between (pos_of_ne_zero he)
  obtain ⟨K,hK,hb⟩ := hY δ hδ
  refine hu.not_ge ((measure_mono ?_).trans hb)
  intro ω hw
  by_contra hh
  exact hw ⟨K,hK,fun i => le_of_not_gt fun hi => hh ⟨i,hi⟩⟩

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.EvidenceMesh
public import NonparametricBayes.Contraction.FullEvidence

/-! # Localization and empirical Bayes contraction from one anchor
Rousseau and Szabó, arXiv:1504.04814v3, (B1), Theorem 2.1,
Corollary 2.1, PDF pp. 9–10. Only a single marginal likelihood
needs a lower bound. No maximizer measurability is needed for
the outer probability estimates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace NonparametricBayes
open Hellinger

theorem anchor_tail_le {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {prior : Measure Θ} [IsFiniteMeasure prior]
    {K : Kernel Θ X} [IsMarkovKernel K]
    {w : X → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {W : Set Θ} (hW : MeasurableSet W)
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    {t : ℝ} (ht : 0 < t) (hp : layerDecay (t/24) ≤ prior W)
    (hi : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t/24 ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal (t/24)) :
    P {x | (∫⁻ θ, w x θ ∂prior) < layerDecay (t/8)} ≤ ENNReal.ofReal (24/t) := by
  have hd : 0 < t/24 := by positivity
  have hh :=
      measure_lintegral_lt_le_of_moment («π» := prior) hw hW hV hd (by norm_num : (1:ℝ) ≤ 2) hi
  refine le_trans (measure_mono ?_) (hh.trans_eq ?_)
  · intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    refine lt_of_lt_of_le hx ?_
    rw [show t/8 = t/24+t/24+t/24 by ring,layerDecay_add]
    exact mul_le_mul' le_rfl hp
  rw [rpow_two,← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hd)]
  congr 1
  field_simp

theorem at_most_tail_plus_le {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {q : X → ℝ≥0∞}
    (hq : ∀ x, q x ≤ 1) (s : ℝ≥0∞) :
    (∫⁻ x, q x ∂P) ≤ s + P {x | s ≤ q x} := by
  let A := {x | s ≤ q x}
  refine le_trans (b := ∫⁻ x, s + A.indicator 1 x ∂P) (lintegral_mono fun x => ?_) ?_
  · by_cases hx : s ≤ q x
    · rw [indicator_of_mem (show x ∈ A from hx),Pi.one_apply]
      exact (hq x).trans le_add_self
    exact (le_of_not_ge hx).trans le_self_add
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add le_rfl (lintegral_indicator_one_le _)

theorem tendsto_layerDecay {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l atTop)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => layerDecay (t i/a)) l (𝓝 0) := by
  have hh := ht.atTop_mul_const (inv_pos.mpr ha)
  simpa only [layerDecay,Function.comp_def,div_eq_mul_inv,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp hh)

theorem tendsto_ofReal_add_layerDecay {I : Type*} {l : Filter I} {t : I → ℝ}
    (ht : Tendsto t l atTop) :
    Tendsto (fun i => ENNReal.ofReal (24/t i) + 5*layerDecay (t i/2)) l (𝓝 0) := by
  have he := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (5:ℝ≥0∞)))
    (Or.inl (by norm_num)) (tendsto_layerDecay ht zero_lt_two) (Or.inr (by finiteness))
  have hu := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (24:ℝ))).div_atTop ht)
  simpa using hu.add he

variable {I : Type*} {l : Filter I} {X Λ : I → Type*} [∀ i, MeasurableSpace (X i)]
    {P : ∀ i, Measure (X i)} {t : I → ℝ}
    {m : ∀ i, Λ i → X i → ℝ≥0∞} {D : ∀ i, Set (Λ i)}
    {best : ∀ i, X i → Λ i} {anchor : ∀ i, X i → ℝ≥0∞}

theorem tendsto_mmle_localization (ht : Tendsto t l atTop)
    (h : ∀ᶠ i in l, EvidenceMesh (P i) (m i) (D i) (t i))
    (hA : ∀ᶠ i in l, P i {x | anchor i x < layerDecay (t i/8)} ≤ ENNReal.ofReal (24/t i))
    (hb : ∀ᶠ i in l, ∀ x, anchor i x ≤ m i (best i x) x) :
    Tendsto (fun i => P i {x | best i x ∈ D i}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ofReal_add_layerDecay ht) (.of_forall fun _ => bot_le) ?_
  filter_upwards [h,hA,hb,ht.eventually (eventually_ge_atTop 0)] with i hi ha hbi hti
  refine (hi.locate_le (anchor := anchor i) hti (fun x hx => hx.trans (hbi x))).trans ?_
  exact add_le_add ((measure_mono fun _ hx => lt_of_lt_of_le hx
    (transport_decay_mono (by linarith : t i/8 ≤ t i/4))).trans ha) le_rfl

theorem empiricalBayes_contraction [∀ i, IsProbabilityMeasure (P i)]
    {Z q : ∀ i, X i → ℝ≥0∞}
    (ht : Tendsto t l atTop)
    (h : ∀ᶠ i in l, EvidenceMesh (P i) (m i) (D i) (t i))
    (hD : Tendsto (fun i => P i {x | best i x ∉ D i}) l (𝓝 0))
    (hA : ∀ᶠ i in l, P i {x | anchor i x < layerDecay (t i/8)} ≤ ENNReal.ofReal (24/t i))
    (hb : ∀ᶠ i in l, ∀ x, anchor i x ≤ Z i x)
    (hp : ∀ᶠ i in l, ∀ x, q i x ≤ 1)
    (hq : ∀ᶠ i in l, ∀ x, best i x ∈ D i → Z i x*q i x ≤ m i (best i x) x) :
    Tendsto (fun i => ∫⁻ x, q i x ∂P i) l (𝓝 0) := by
  have hu :=
      (tendsto_layerDecay ht (by norm_num : (0:ℝ) < 8)).add
        (hD.add (tendsto_ofReal_add_layerDecay ht))
  rw [zero_add,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h,hA,hb,hp,hq,ht.eventually (eventually_ge_atTop 0)]
    with i hi ha hbi hpi hqi hti
  refine (at_most_tail_plus_le hpi _).trans (add_le_add le_rfl
    ((hi.posterior_tail_le hti hqi).trans ?_))
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add
    ((measure_mono fun x hx => lt_of_le_of_lt (hbi x) hx).trans ha) le_rfl)

end NonparametricBayes

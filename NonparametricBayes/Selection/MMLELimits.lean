/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MMLEWitness

/-! # Empirical Bayes limits on varying experiments
Rousseau and Szabó, arXiv:1504.04814v3, PDF pp. 9–10.
Combine a witness with a tested mesh on each side of the
oracle set. The two total budgets can differ. Results concern
the common likelihood update at the maximizer.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes

theorem weighted_update_le {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (w : Θ → ℝ≥0∞) {F : Measure Θ}
    {B : Set Θ} (hb : MeasurableSet B) (hf : F B = 0) :
    (∫⁻ θ, w θ ∂prior) * weightedUpdate prior w F B ≤ ∫⁻ θ in B, w θ ∂prior := by
  by_cases h : (∫⁻ θ, w θ ∂prior) ∈ Ioo (0:ℝ≥0∞) ∞
  · rw [weightedUpdate_apply h hb,ENNReal.div_eq_inv_mul,← mul_assoc,
      ENNReal.mul_inv_cancel h.1.ne' h.2.ne,one_mul]
  rw [weightedUpdate,ite_eq_right h,hf,mul_zero]
  exact bot_le

variable {I : Type*} {l : Filter I} {X Θ Λ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {prior : ∀ i, Λ i → Measure (Θ i)} [∀ i a, IsProbabilityMeasure (prior i a)]
    {w : ∀ i, X i → Θ i → ℝ≥0∞} {t : I → ℝ}
    {D : ∀ i, Set (Λ i)} {best : ∀ i, X i → Λ i}

/-- The hyperparameter `best i x` maximizes the marginal likelihood for every row `i` and every
observation `x`. -/
def IsMarginalMaximizer (prior : ∀ i, Λ i → Measure (Θ i))
    (w : ∀ i, X i → Θ i → ℝ≥0∞) (best : ∀ i, X i → Λ i) :=
  ∀ i x a, marginal (prior i) (w i) a x ≤ marginal (prior i) (w i) (best i x) x

theorem tendsto_mmle_locates (hsel : IsMarginalMaximizer prior w best)
    (ht : Tendsto t l atTop)
    (hw : ∀ᶠ i in l, Measurable (Function.uncurry (w i)))
    (hW : ∀ᶠ i in l, ∃ (a : Λ i) (v : ℝ), 24*v ≤ t i ∧
      AnchorBudget (P i) (K i) (prior i a) (w i) v)
    (hD : ∀ᶠ i in l, EvidenceMesh (P i) (marginal (prior i) (w i)) (D i)ᶜ (t i)) :
    Tendsto (fun i => P i {x | best i x ∉ D i}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ofReal_add_layerDecay ht) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw,hW,hD,ht.eventually (eventually_gt_atTop 0)] with i hi he hd hu
  obtain ⟨a,v,hv,h⟩ := he
  have h₁ := hd.locate_le (best := best i) (anchor := marginal (prior i) (w i) a) hu.le
    (fun x hx => hx.trans (hsel i x a))
  refine h₁.trans (add_le_add ?_ le_rfl)
  exact (measure_mono fun _ hx => lt_of_lt_of_le hx
    (transport_decay_mono (by linarith : t i/8 ≤ t i/4))).trans
      (h.measure_marginal_lt_layerDecay_le hi hu hv)

theorem tendsto_mmle_posterior (hsel : IsMarginalMaximizer prior w best)
    (ht : Tendsto t l atTop)
    (hw : ∀ᶠ i in l, Measurable (Function.uncurry (w i)))
    (hW : ∀ᶠ i in l, ∃ (a : Λ i) (v : ℝ), 24*v ≤ t i ∧
      AnchorBudget (P i) (K i) (prior i a) (w i) v)
    (hl : Tendsto (fun i => P i {x | best i x ∉ D i}) l (𝓝 0))
    {B : ∀ i, Set (Θ i)} (hb : ∀ᶠ i in l, MeasurableSet (B i))
    (hD : ∀ᶠ i in l,
      EvidenceMesh (P i) (restrictedMarginal (prior i) (w i) (B i)) (D i) (t i))
    (F : ∀ i, X i → Measure (Θ i)) [∀ i x, IsProbabilityMeasure (F i x)]
    (hf : ∀ᶠ i in l, ∀ x, F i x (B i) = 0) :
    Tendsto (fun i => ∫⁻ x, weightedUpdate (prior i (best i x)) (w i x) (F i x) (B i) ∂P i)
      l (𝓝 0) := by
  let q := fun i x => weightedUpdate (prior i (best i x)) (w i x) (F i x) (B i)
  have hd := (tendsto_layerDecay ht (by norm_num : (0:ℝ) < 8)).add
    (hl.add (tendsto_ofReal_add_layerDecay ht))
  rw [zero_add,zero_add] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw,hW,hb,hD,hf,ht.eventually (eventually_gt_atTop 0)]
    with i hi he hB hmesh hF hu
  obtain ⟨a,v,hv,h⟩ := he
  have h₁ := hmesh.posterior_tail_le (q := q i) (best := best i)
    (Z := fun x => marginal (prior i) (w i) (best i x) x) hu.le
    (fun x _ => weighted_update_le _ _ hB (hF x))
  refine (at_most_tail_plus_le (P := P i) (q := q i) (fun _ => prob_le_one) _).trans
    (add_le_add le_rfl (h₁.trans ?_))
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add
    ((measure_mono fun x hx => lt_of_le_of_lt (hsel i x a) hx).trans
      (h.measure_marginal_lt_layerDecay_le hi hu hv)) le_rfl)

end NonparametricBayes

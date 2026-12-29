/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterPairs
import EmpiricalProcess.Bootstrap.ExchangeableMultiplier
import EmpiricalProcess.Bootstrap.MultiplierJointStarLimsup

/-! # Transfer of local outer means to multiplier averages
GV (2017), Theorem 12.2, pp. 364–365. Use an additive constant
for all small blocks and a square-root coefficient for all large ones.
This version requires neither a countable class nor exchangeability
for the deterministic bound on the integrated weights.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace NonparametricBayes.OuterTest

variable {n : ℕ} {β : Finset (Fin n) → ℝ≥0∞} {C M : ℝ≥0∞}

def envelopePrice (C M : ℝ≥0∞) (k : ℕ) :=
  (if 1 ≤ k then C else 0) + ENNReal.ofReal √(k:ℝ)*M

theorem envelopePrice_mono (C M : ℝ≥0∞) : Monotone (envelopePrice C M) := by
  intro a b h
  unfold envelopePrice
  apply add_le_add _ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (sqrt_le_sqrt (by exact_mod_cast h))) _)
  split_ifs <;> first | exact le_rfl | exact bot_le | omega

theorem layer_price_le (h : ∀ S, β S ≤ envelopePrice C M S.card) (v : Fin n → ℝ) :
    ∑ S, layerMass v S * β S ≤ C * (⨆ i, ‖v i‖ₑ) + layerWeight v * M := by
  rw [← lintegral_levelSet_eq_sum v β]
  refine le_trans ?_ (lintegral_levelCount_le v C M)
  exact lintegral_mono fun t => (h _).trans
    (envelopePrice_mono C M (card_filter_lt_le_levelCount v t))

theorem expected_price_le (h : ∀ S, β S ≤ envelopePrice C M S.card)
    (Q : Measure (Fin n → ℝ)) {ψ : ℝ → ℝ} (hm : Measurable ψ) (hψ : ∀ x, |ψ x| ≤ |x|) :
    ∑ S, meanLayerMass Q ψ S * β S ≤
      C * (∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q) + (∫⁻ w, layerWeight w ∂Q)*M := by
  let φ := fun w : Fin n → ℝ => fun i => ψ (w i)
  have hf : Measurable φ := measurable_comp_coord hm
  have hu : Measurable (fun w : Fin n → ℝ => ⨆ i, ‖ψ (w i)‖ₑ) :=
    Measurable.iSup fun i => (hm.comp (measurable_pi_apply i)).eNorm
  have he : ∑ S, meanLayerMass Q ψ S * β S =
      ∫⁻ w, ∑ S, layerMass (φ w) S * β S ∂Q := by
    have hh (S : Finset (Fin n)) : Measurable fun w => layerMass (φ w) S * β S :=
      ((measurable_layerMass S).comp hf).mul_const _
    rw [lintegral_finsetSum _ fun S _ => hh S]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : Measurable (fun w => layerMass (φ w) S) := (measurable_layerMass S).comp hf
    rw [lintegral_mul_const _ hS]
    rfl
  rw [he]
  refine (lintegral_mono fun w => layer_price_le h (φ w)).trans ?_
  refine le_trans ?_ (integrated_bound_mono hψ C M)
  have hl : Measurable (fun w => layerWeight (φ w)) := measurable_layerWeight.comp hf
  have hu' : Measurable (fun w => ⨆ i, ‖φ w i‖ₑ) := hu
  rw [lintegral_add_right _ (hl.mul_const _),lintegral_mul_const _ hl,
    lintegral_const_mul _ hu']

variable {X T : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (H : T → X → ℝ)

def summed (H : T → X → ℝ) (n : ℕ) (x : Fin n → X) := ⨆ t, ‖∑ i, H t (x i)‖ₑ

def blockMean (P : Measure X) (H : T → X → ℝ) (n : ℕ) :=
  outerLIntegral (Measure.pi fun _ : Fin n => P) (summed H n)

theorem subsetSupMean_pi_le_blockMean (S : Finset (Fin n)) :
    subsetSupMean (Measure.pi fun _ : Fin n => P)
      (fun x i t => H t (x i)) S ≤ blockMean P H S.card := by
  let e := S.equivFin
  let idx := fun j : Fin S.card => (e.symm j).val
  let A := Measure.pi fun _ : Fin n => P
  let B := Measure.pi fun _ : Fin S.card => P
  let f := fun x : Fin n → X => fun j => x (idx j)
  have hp : MeasurePreserving f A B := by
    have hi : Function.Injective idx := Subtype.val_injective.comp e.symm.injective
    have hj := (iIndepFun_pi (μ := fun _ : Fin n => P)
      (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)).precomp hi
    refine ⟨Measurable.of_eval fun j => measurable_pi_apply (idx j),?_⟩
    have h := hj.map_fun_eq_pi_map fun i => (measurable_pi_apply (idx i)).aemeasurable
    refine h.trans ?_
    exact congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun _ : Fin n => P) (idx i)).map_eq)
  let W := measurableCover B (summed H S.card)
  have hm : Measurable W := measurable_measurableCover _ _
  have he (x : Fin n → X) (t : T) : ∑ i ∈ S, H t (x i) =
      ∑ j, H t (f x j) := by
    rw [← S.sum_attach (fun i => H t (x i))]
    exact (Equiv.sum_comp e.symm (fun i : S => H t (x i.val))).symm
  unfold blockMean subsetSupMean
  conv_rhs => rw [outerLIntegral_eq_lintegral_measurableCover]
  refine (outerLIntegral_le_lintegral (hm.comp hp.measurable) ?_).trans_eq (hp.lintegral_comp hm)
  intro x
  simp_rw [he]
  exact le_measurableCover B (summed H S.card) (f x)

theorem outerLIntegral_prod_pi_le (hb : ∀ k, blockMean P H k ≤ envelopePrice C M k)
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod Q)
      (fun z => ⨆ t, ‖∑ i, z.2 i * H t (z.1 i)‖ₑ) ≤
      2 * (C * (∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q) + (∫⁻ w, layerWeight w ∂Q)*M) := by
  let Z := fun (x : Fin n → X) i t => H t (x i)
  let μ := Measure.pi fun _ : Fin n => P
  have hh (S : Finset (Fin n)) : subsetSupMean μ Z S ≤ envelopePrice C M S.card :=
    (subsetSupMean_pi_le_blockMean P H S).trans (hb S.card)
  refine (outerLIntegral_prod_le_sum_layer μ Z Q).trans ?_
  rw [two_mul]
  simp only [mul_add,Finset.sum_add_distrib]
  simp_rw [mul_comm (subsetSupMean μ Z _)]
  exact add_le_add (expected_price_le hh Q (measurable_id.max measurable_const) abs_max_zero_le)
    (expected_price_le hh Q (measurable_neg.max measurable_const) abs_max_neg_zero_le)


theorem blockMean_le (hn : 0 < n) :
    blockMean P H n ≤ ENNReal.ofReal √(n:ℝ) *
      outerLIntegral (Measure.pi fun _ : Fin n => P) (rowNorm H n) := by
  refine le_trans ?_ (outerLIntegral_const_mul_le _ _)
  apply outerLIntegral_mono
  intro x
  unfold rowNorm summed
  rw [iSup_enorm_inv_sqrt_mul hn,← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]

theorem blockMean_ne_top {G : X → ℝ} (hm : AEMeasurable G P) (hi : Integrable G P)
    (hg : ∀ t x, |H t x| ≤ G x) (k : ℕ) : blockMean P H k ≠ ⊤ := by
  let R := fun _ : Fin k => P
  let A := fun (i : Fin k) (x : Fin k → X) => ENNReal.ofReal (G (x i))
  have ha (i : Fin k) : AEMeasurable (A i) (Measure.pi R) :=
    (hm.aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval R i)).aemeasurable.ennreal_ofReal
  have he (x : Fin k → X) : summed H k x ≤ ∑ i, A i x := by
    refine iSup_le fun t => (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hg t _)
  refine ne_top_of_le_ne_top ?_
    (outer_le (μ := Measure.pi R) (W := fun x => ∑ i, A i x)
      (by
        rw [show (fun x => ∑ i, A i x) = ∑ i, A i by funext x;rw [Finset.sum_apply]]
        exact Finset.aemeasurable_sum _ fun i _ => ha i) he)
  rw [lintegral_finsetSum' _ fun i _ => ha i]
  exact ENNReal.sum_ne_top.mpr fun i _ =>
    ((measurePreserving_eval R i).integrable_comp_of_integrable hi).lintegral_lt_top.ne

theorem exists_blockMean_le_envelopePrice {G : X → ℝ} (hm : AEMeasurable G P) (hi : Integrable G P)
    (hg : ∀ t x, |H t x| ≤ G x)
    (h : ∀ᶠ k : ℕ in atTop, outerLIntegral (Measure.pi fun _ : Fin k => P)
      (rowNorm H k) ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, blockMean P H k ≤ envelopePrice C M k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨∑ j ∈ Finset.range K, blockMean P H j,
    ENNReal.sum_ne_top.mpr fun j _ => blockMean_ne_top P H hm hi hg j,fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have he : summed H 0 = fun _ => 0 := by funext x;simp [summed]
    rw [blockMean,he,outerLIntegral_of_measurable measurable_const,lintegral_zero]
    exact bot_le
  rw [envelopePrice,ite_eq_left (show 1 ≤ k from hk)]
  rcases le_or_gt K k with ht|ht
  · exact (blockMean_le P H hk).trans ((mul_le_mul_right (hK k ht) _).trans le_add_self)
  exact (Finset.single_le_sum (f := blockMean P H) (fun _ _ => bot_le)
    (Finset.mem_range.mpr ht)).trans le_self_add

end NonparametricBayes.OuterTest
end

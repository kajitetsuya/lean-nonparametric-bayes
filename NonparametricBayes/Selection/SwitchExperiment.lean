/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SwitchPriors
public import NonparametricBayes.Contraction.Experiment

/-! # A uniquely maximizing hyperparameter for each observable token
Rousseau and Szabó, arXiv:1504.04814v3, Corollary 2.1,
PDF p. 10. The extra observation symbol has zero probability
at truth. It absorbs half the mass of each shorter signal.
The displayed evidence here uses counting measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Classical
namespace NonparametricBayes.SwitchGrid

variable {k : ℕ} {r : ℝ} {α : ℝ≥0∞}

attribute [local instance] discreteOption measurableSingletonClass_option
    isProbabilityMeasure_tokenLaw

def chance (b : Bool) : ℝ≥0∞ := if b then 1 else 1/2

theorem chance_le (b : Bool) : chance b ≤ 1 := by
  cases b <;> norm_num [chance]

def tokenResponse (k : ℕ) : Option (Bool × Fin k) → Measure (Token k)
  | none => tokenLaw k
  | some p => atomMix (chance p.1) (some p.2) (Measure.dirac none)

theorem isProbabilityMeasure_tokenResponse [NeZero k] (p : Option (Bool × Fin k)) :
    IsProbabilityMeasure (tokenResponse k p) := by
  cases p with
  | none => exact isProbabilityMeasure_tokenLaw _
  | some p => exact isProbabilityMeasure_atomMix _ _ _ (chance_le _)

theorem measure_tokenLaw_singleton_eq_inv (j : Fin k) : tokenLaw k {some j} = (k:ℝ≥0∞)⁻¹ := by
  have he : (some : Fin k → Token k) ⁻¹' {some j} = {j} := by ext; simp
  rw [tokenLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he,
    uniformOn_univ,Measure.count_singleton,Fintype.card_fin,one_div]

theorem measure_tokenLaw_singleton_eq_zero (k : ℕ) : tokenLaw k {none} = 0 := by
  rw [tokenLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rw [show (some : Fin k → Token k) ⁻¹' {none} = ∅ by ext;simp,measure_empty]

theorem token_ae (k : ℕ) : ∀ᵐ x ∂tokenLaw k, ∃ j, x = some j := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_tokenLaw_singleton_eq_zero k)] with x hx
  cases x with
  | none => exact (hx rfl).elim
  | some j => exact ⟨j,rfl⟩

def law (k : ℕ) (r : ℝ) (x : Space) := tokenResponse k (decode k r x)

def like (r : ℝ) (y : Token k) (x : Space) := law k r x {y}

theorem law_eq_tokenLaw (k : ℕ) (hr : 0 < r) (hu : 3*r < 1) {x : Space} (hx : ‖x‖ ≤ r) :
    law k r x = tokenLaw k := by rw [law,decode_eq_none k hr hu hx,tokenResponse]

theorem law_eq_tokenResponse (hr : 0 < r) (p : Bool × Fin k) :
    law k r (location r p) = tokenResponse k (some p) := by
  rw [law,decode_eq_some hr (location_mem_patch r p)]

theorem like_eq_ite (hr : 0 < r) (l i j : Fin k) :
    like r (some j) (emit r l (some i)) =
      if i = j then chance (decide (l=j)) else 0 := by
  rw [like,emit,law_eq_tokenResponse hr,tokenResponse,direction,atomMix,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases h : i = j <;> simp [h]

variable [MeasurableSpace Space] [BorelSpace Space]

def experiment (k : ℕ) (hr : 0 < r) : Kernel Space (Token k) where
  toFun := law k r
  measurable' := (measurable_of_countable _).comp (decode_measurable k hr)

theorem isMarkovKernel_experiment [NeZero k] (hr : 0 < r) :
    IsMarkovKernel (experiment k hr) := ⟨fun _ => isProbabilityMeasure_tokenResponse _⟩

theorem like_measurable (k : ℕ) (hr : 0 < r) :
    Measurable (Function.uncurry (like (k := k) r)) :=
  measurable_from_prod_countable_right fun y =>
    (experiment k hr).measurable_coe (measurableSet_singleton y)

theorem experiment_eq_withDensity_count (hr : 0 < r) (x : Space) :
    experiment k hr x = (Measure.count : Measure (Token k)).withDensity
      (fun y => like r y x) := by
  apply Measure.ext_of_singleton
  intro y
  rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,Measure.count_singleton,mul_one]
  rfl

omit [BorelSpace Space] in
theorem prior_integral (l : Fin k) (α : ℝ≥0∞) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ, f θ ∂prior r α l) = α*f 0 + (1-α)*
      ∫⁻ i, f (emit r l (some i)) ∂uniformOn univ := by
  rw [prior,lintegral_map hf (measurable_of_countable _),draw,atomMix,lintegral_add_measure,
    lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    lintegral_dirac,tokenLaw,lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

def evidence (r : ℝ) (α : ℝ≥0∞) (l : Fin k) (y : Token k) :=
  ∫⁻ θ, like r y θ ∂prior r α l

theorem evidence_token_eq (hr : 0 < r) (hu : 3*r < 1) (α : ℝ≥0∞) (l j : Fin k) :
    evidence r α l (some j) =
      (α+(1-α)*chance (decide (l=j)))*(k:ℝ≥0∞)⁻¹ := by
  have hm : Measurable (like r (some j)) := (experiment k hr).measurable_coe (measurableSet_singleton _)
  have he : (fun i => like r (some j) (emit r l (some i))) =
      ({j} : Set (Fin k)).indicator (fun _ => chance (decide (l=j))) := by
    ext i
    simp [like_eq_ite hr,indicator]
  rw [evidence,prior_integral l α hm,he,lintegral_indicator (measurableSet_singleton _),
    setLIntegral_const,uniformOn_univ,Measure.count_singleton,Fintype.card_fin,one_div,
    like,law_eq_tokenLaw k hr hu
      (by simpa using hr.le),measure_tokenLaw_singleton_eq_inv,add_mul,mul_assoc]

theorem evidence_winner_eq (hr : 0 < r) (hu : 3*r < 1) (ha : α ≤ 1) (j : Fin k) :
    evidence r α j (some j) = (k:ℝ≥0∞)⁻¹ := by
  simp [evidence_token_eq hr hu,chance,add_tsub_cancel_of_le ha]

theorem strict_winner_lt [NeZero k] (hr : 0 < r) (hu : 3*r < 1)
    (ha : α < 1) {l j : Fin k} (hne : l ≠ j) :
    evidence r α l (some j) < evidence r α j (some j) := by
  rw [evidence_token_eq hr hu,evidence_winner_eq hr hu ha.le]
  have he : chance (decide (l=j)) < 1 := by norm_num [chance,hne]
  have ht := ENNReal.mul_lt_mul_right (tsub_pos_iff_lt.mpr ha).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) he
  rw [mul_one] at ht
  have hp : α+(1-α)*chance (decide (l=j)) < 1 :=
    (ENNReal.add_lt_add_left (ha.trans ENNReal.one_lt_top).ne ht).trans_eq
      (add_tsub_cancel_of_le ha.le)
  have hn : 0 < (k:ℝ≥0∞) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  exact (ENNReal.mul_lt_mul_left (ENNReal.inv_pos.mpr (by finiteness)).ne'
    (ENNReal.inv_lt_top.mpr hn).ne hp).trans_eq (one_mul _)

end NonparametricBayes.SwitchGrid

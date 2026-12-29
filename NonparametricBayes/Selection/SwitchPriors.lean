/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.TransportGeometry
public import Mathlib.Probability.UniformOn

/-! # Priors with one exceptional direction per label
Rousseau and Szabó, arXiv:1504.04814v3, (2.1)–(2.4),
PDF pp. 6–7. Transport preserves the token index. All
moves outside the inner radius are allowed by (C3).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Classical
namespace NonparametricBayes.SwitchGrid

attribute [local instance] discreteOption measurableSingletonClass_option

abbrev Token (k : ℕ) := Option (Fin k)

variable {k : ℕ} {r a : ℝ}

def direction (l j : Fin k) := (decide (l = j),j)

def emit (r : ℝ) (l : Fin k) : Token k → Space
  | none => 0
  | some j => location r (direction l j)

def supportSet (r : ℝ) (l : Fin k) := range (emit r l)

theorem emit_self (hr : 0 < r) (l : Fin k) : ‖emit r l (some l)‖ = 1 := by
  simp [emit,location_norm hr,direction,size]

theorem norm_emit_eq_two_mul (hr : 0 < r) {l j : Fin k} (h : l ≠ j) :
    ‖emit r l (some j)‖ = 2*r := by
  simp [emit,location_norm hr,direction,size,h]

theorem inner_unique_eq_zero (hr : 0 < r) (hu : 3*r < 1) {l : Fin k} {x : Space}
    (hx : x ∈ supportSet r l) (hd : ‖x‖ ≤ r) : x = 0 := by
  obtain ⟨i,rfl⟩ := hx
  cases i with
  | none => rfl
  | some j => exact False.elim (by
      have h : 2*r ≤ ‖emit r l (some j)‖ := le_location hr hu _
      linarith)

theorem eq_emit (hr : 0 < r) {l : Fin k} {x : Space}
    (hx : x ∈ supportSet r l) (hd : 3*r ≤ ‖x‖) : x = emit r l (some l) := by
  obtain ⟨i,rfl⟩ := hx
  cases i with
  | none => rw [emit,norm_zero] at hd;linarith
  | some j =>
    by_cases h : l = j
    · rw [h]
    rw [norm_emit_eq_two_mul hr h] at hd
    linarith

def transport (r : ℝ) (l b : Fin k) (x : Space) :=
  if l = b then x else emit r b ((decode k r x).map Prod.snd)

theorem transport_zero (hr : 0 < r) (hu : 3*r < 1) (l b : Fin k) :
    transport r l b 0 = 0 := by
  simp [transport,decode_eq_none k hr hu (by simpa using hr.le : ‖(0:Space)‖ ≤ r),emit]

theorem transport_comp_emit_eq_emit (hr : 0 < r) (hu : 3*r < 1) (l b : Fin k) :
    transport r l b ∘ emit r l = emit r b := by
  funext i
  cases i with
  | none => exact transport_zero hr hu l b
  | some j =>
    rw [Function.comp_apply,transport]
    split
    · rename_i h
      rw [h]
    rw [emit,decode_eq_some hr (location_mem_patch _ _)]
    rfl

theorem dist_transport_eq_zero (hr : 0 < r) (hu : 3*r < 1)
    (l b : Fin k) {x : Space} (hx : x ∈ supportSet r l) (hd : ‖x‖ ≤ r) :
    dist x (transport r l b x) = 0 := by
  rw [inner_unique_eq_zero hr hu hx hd,transport_zero hr hu,dist_self]

def tokenLaw (k : ℕ) : Measure (Token k) := (uniformOn univ).map some

def atomMix {Y : Type*} [MeasurableSpace Y] (p : ℝ≥0∞) (u : Y) (ν : Measure Y) :=
  p • Measure.dirac u + (1-p) • ν

def draw (k : ℕ) (α : ℝ≥0∞) := atomMix α none (tokenLaw k)

theorem isProbabilityMeasure_tokenLaw (k : ℕ) [NeZero k] : IsProbabilityMeasure (tokenLaw k) := by
  constructor
  rw [tokenLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

theorem isProbabilityMeasure_atomMix {Y : Type*} [MeasurableSpace Y] (p : ℝ≥0∞) (u : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] (hp : p ≤ 1) :
    IsProbabilityMeasure (atomMix p u ν) := by
  constructor
  rw [atomMix,add_apply,smul_apply,smul_apply,
    measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,add_tsub_cancel_of_le hp]

attribute [local instance] isProbabilityMeasure_tokenLaw

variable [MeasurableSpace Space] [BorelSpace Space]

theorem transport_measurable (hr : 0 < r) (l b : Fin k) :
    Measurable (transport r l b) := by
  unfold transport
  by_cases h : l = b
  · simp only [h,ite_true];exact measurable_id
  have hm : Measurable (fun o : Option (Bool × Fin k) => emit r b (o.map Prod.snd)) :=
    measurable_of_countable _
  simpa only [ite_eq_right h,Function.comp_def] using hm.comp (decode_measurable k hr)

def prior (r : ℝ) (α : ℝ≥0∞) (l : Fin k) := (draw k α).map (emit r l)

theorem map_transport_eq_prior (hr : 0 < r) (hu : 3*r < 1) (α : ℝ≥0∞) (l b : Fin k) :
    (prior r α l).map (transport r l b) = prior r α b := by
  rw [prior,Measure.map_map (transport_measurable hr _ _) (measurable_of_countable _),
    transport_comp_emit_eq_emit hr hu,prior]

theorem ae_mem_supportSet (r : ℝ) (α : ℝ≥0∞) (l : Fin k) :
    ∀ᵐ x ∂prior r α l, x ∈ supportSet r l := by
  have hm : MeasurableSet (supportSet r l) := (Set.countable_range _).measurableSet
  exact (ae_map_iff (measurable_of_countable (emit r l)).aemeasurable hm).mpr
    (ae_of_all _ fun i => mem_range_self i)

theorem prior_ball_eq (hr : 0 < r) (hu : 3*r < 1) (ha : 0 ≤ a) (hh : a ≤ r)
    (α : ℝ≥0∞) (l : Fin k) : prior r α l (closedBall 0 a) = α := by
  have he : emit r l ⁻¹' closedBall 0 a = {none} := by
    ext i
    cases i with
    | none => simp [emit,ha]
    | some j =>
      have he : a < ‖emit r l (some j)‖ :=
        lt_of_lt_of_le (by linarith : a < 2*r) (le_location hr hu _)
      simp [mem_closedBall,not_le.mpr he]
  rw [prior,Measure.map_apply (measurable_of_countable _) measurableSet_closedBall,he,
    draw,atomMix,add_apply,smul_apply,smul_apply,
    tokenLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he' : (some : Fin k → Token k) ⁻¹' {none} = ∅ := by ext; simp
  simp [he']

end NonparametricBayes.SwitchGrid

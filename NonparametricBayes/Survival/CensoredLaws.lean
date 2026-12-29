/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.PoissonHazards
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The law of a right censored observation
GV (2017), Sections 13.1 and 13.4, pp. 392–406. A survival time may be infinite, so that improper distributions are allowed. The observation is the smaller one of the survival time and the censoring time, with an indicator of failure. For a discrete survival function, its law is the sum of the masses at the jump times up to the censoring time, and of the survival probability at the censoring time.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CensoredLaws
open FinitePoisson HazardSums

/-- The censored observation: the observed time, and whether a failure is observed. -/
def observe (C : ℝ) (x : EReal) : ℝ × Bool := if x ≤ C then (x.toReal,true) else (C,false)

theorem measurable_observe : Measurable fun p : ℝ × EReal => observe p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_snd (measurable_coe_real_ereal.comp measurable_fst)) ((measurable_ereal_toReal.comp measurable_snd).prodMk measurable_const) (measurable_fst.prodMk measurable_const)

variable {Y : Type*} [MeasurableSpace Y] {a : ℝ × Y → ℝ≥0∞}

/-- The survival function of P is exp(-A) at C and at the rational times before C, where A is the sum of the jump sizes. These times determine the law of an observation that is censored at C. -/
def HasSurvival (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) (P : Measure EReal) (C : ℝ) : Prop :=
  P (Ioi (C : EReal)) = expNeg (through a N C) ∧ ∀ q : ℚ, (q : ℝ) ≤ C → P (Ioi ((q : ℝ) : EReal)) = expNeg (through a N q)

/-- The masses of the observed failures. -/
def failureLaw (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) (C : ℝ) : Measure (ℝ × Bool) :=
  (N.withDensity ({z : ℝ × Y | z.1 ≤ C}.indicator fun z => expNeg (before a N z.1)*chance a z)).map fun z => (z.1,true)

theorem measurable_before (ha : Measurable a) (N : Measure (ℝ × Y)) [SFinite N] : Measurable (before a N) := by
  have h₁ : Measurable fun q : ℝ × (ℝ × Y) => {z : ℝ × Y | z.1 < q.1}.indicator a q.2 :=
    Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst) (ha.comp measurable_snd) measurable_const
  exact h₁.lintegral_prod_right'

/-- The probability of a failure up to a time. -/
theorem upto_eq {N : Measure (ℝ × Y)} {P : Measure EReal} [IsProbabilityMeasure P] {t : ℝ} (hP : P (Ioi (t : EReal)) = expNeg (through a N t)) (ht : failures a N t+expNeg (through a N t) = 1) : P (Iic (t : EReal)) = failures a N t := by
  have h₁ := prob_add_prob_compl (μ := P) (measurableSet_Iic (a := (t : EReal)))
  rw [compl_Iic,hP,← ht] at h₁
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top (expNeg_le_one _))).mp h₁

/-- The density of the failure times. -/
def rate (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) (z : ℝ × Y) : ℝ≥0∞ := expNeg (before a N z.1)*chance a z

theorem measurable_rate (ha : Measurable a) (N : Measure (ℝ × Y)) [SFinite N] : Measurable (rate a N) :=
  (measurable_expNeg.comp ((measurable_before ha N).comp measurable_fst)).mul (measurable_chance ha)

/-- The sum of the failure masses tends to zero in the distant past. -/
theorem tendsto_failures (ha : Measurable a) {N : Measure (ℝ × Y)} [SFinite N]
    (h : ∀ q : ℚ, failures a N q+expNeg (through a N q) = 1) :
      Tendsto (fun n : ℕ => failures a N ((-(n : ℚ) : ℚ) : ℝ)) atTop (𝓝 0) := by
  have h₀ : failures a N ((0 : ℚ) : ℝ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (h 0).le)
  have h₁ : Tendsto (fun n : ℕ => failures a N ((-(n : ℚ) : ℚ) : ℝ)) atTop (𝓝 (∫⁻ _, 0 ∂N)) := by
    refine tendsto_lintegral_of_dominated_convergence ({z : ℝ × Y | z.1 ≤ ((0 : ℚ) : ℝ)}.indicator (rate a N)) (fun n => (measurable_rate ha N).indicator (measurableSet_upto _)) (fun n => ae_of_all _ fun z => ?_) h₀ (ae_of_all _ fun z => ?_)
    · refine indicator_le_indicator_of_subset (fun z hz => ?_) (fun _ => zero_le) z
      have h₂ : z.1 ≤ ((-(n : ℚ) : ℚ) : ℝ) := hz
      have h₃ : (0 : ℝ) ≤ n := n.cast_nonneg
      change z.1 ≤ ((0 : ℚ) : ℝ)
      push_cast at h₂ ⊢
      linarith
    · obtain ⟨m,hm⟩ := exists_nat_gt (-z.1)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn => ?_)
      refine (indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ ((-(n : ℚ) : ℚ) : ℝ)}) (fun hz => ?_) _).symm
      have h₂ : z.1 ≤ ((-(n : ℚ) : ℚ) : ℝ) := hz
      push_cast at h₂
      have h₃ : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
  rwa [lintegral_zero] at h₁

/-- A survival time is not the infinite past. -/
theorem no_bot (ha : Measurable a) {N : Measure (ℝ × Y)} [SFinite N] {P : Measure EReal} [IsProbabilityMeasure P] {C : ℝ} (hP : HasSurvival a N P C) (h : ∀ q : ℚ, failures a N q+expNeg (through a N q) = 1) : P {(⊥ : EReal)} = 0 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-C)
  refine le_antisymm
      (ge_of_tendsto (tendsto_failures ha h) ((eventually_ge_atTop m).mono fun n hn => ?_)) zero_le
  have h₁ : ((-(n : ℚ) : ℚ) : ℝ) ≤ C := by
    have h₂ : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    push_cast
    linarith
  rw [← upto_eq (hP.2 _ h₁) (h _)]
  exact measure_mono (singleton_subset_iff.mpr (mem_Iic.mpr bot_le))

/-- The law of the failure time on the observed failures. -/
theorem failure_times_eq (ha : Measurable a) {N : Measure (ℝ × Y)} [SFinite N] {P : Measure EReal}
    [IsProbabilityMeasure P] {C : ℝ} (hP : HasSurvival a N P C)
    (hC : failures a N C+expNeg (through a N C) = 1) (hq : ∀ q : ℚ, failures a N q+expNeg (through a N q) = 1) :
    (P.restrict (Iic (C : EReal))).map EReal.toReal = (N.withDensity ({z : ℝ × Y | z.1 ≤ C}.indicator (rate a N))).map Prod.fst := by
  have h₀ : ∀ᵐ x ∂P, x ≠ ⊥ := measure_eq_zero_iff_ae_notMem.mp (no_bot ha hP hq)
  have h₁ (t : ℝ) : (P.restrict (Iic (C : EReal))).map EReal.toReal (Iic t) = P (Iic ((min t C : ℝ) : EReal)) := by
    rw [Measure.map_apply measurable_ereal_toReal measurableSet_Iic,Measure.restrict_apply (measurable_ereal_toReal measurableSet_Iic)]
    refine measure_congr ?_
    filter_upwards [h₀] with x hx
    change (x.toReal ≤ t ∧ x ≤ C) ↔ x ≤ ((min t C : ℝ) : EReal)
    induction x with
    | bot => exact (hx rfl).elim
    | coe x => simp only [EReal.toReal_coe,EReal.coe_le_coe_iff,le_min_iff]
    | top => simp
  have h₂ (t : ℝ) : (N.withDensity ({z : ℝ × Y | z.1 ≤ C}.indicator (rate a N))).map Prod.fst (Iic t) = failures a N (min t C) := by
    rw [Measure.map_apply measurable_fst measurableSet_Iic,withDensity_apply _ (measurable_fst measurableSet_Iic),← lintegral_indicator (measurable_fst measurableSet_Iic),indicator_indicator]
    have h₃ : (Prod.fst ⁻¹' Iic t ∩ {z : ℝ × Y | z.1 ≤ C}) = {z : ℝ × Y | z.1 ≤ min t C} := by
      ext z
      exact le_min_iff.symm
    rw [h₃]
    rfl
  have h₃ (q : ℚ) : P (Iic ((min (q : ℝ) C : ℝ) : EReal)) = failures a N (min (q : ℝ) C) := by
    rcases le_total (q : ℝ) C with h | h
    · rw [min_eq_left h]
      exact upto_eq (hP.2 q h) (hq q)
    · rw [min_eq_right h]
      exact upto_eq hP.1 hC
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_
  · rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    rw [h₁,h₂,h₃ q]
  · rw [Measure.map_apply measurable_ereal_toReal .univ,Measure.map_apply measurable_fst .univ,preimage_univ,preimage_univ,Measure.restrict_apply_univ,withDensity_apply _ .univ,setLIntegral_univ,upto_eq hP.1 hC]
    rfl

/-- The law of a censored observation. The jump identity is needed at the rational times and at the censoring time. -/
theorem map_observe_eq_failureLaw (ha : Measurable a) {N : Measure (ℝ × Y)} [SFinite N]
    {P : Measure EReal} [IsProbabilityMeasure P] {C : ℝ} (hP : HasSurvival a N P C)
    (hC : failures a N C+expNeg (through a N C) = 1) (hq : ∀ q : ℚ, failures a N q+expNeg (through a N q) = 1) :
    P.map (observe C) = failureLaw a N C+expNeg (through a N C) • Measure.dirac (C,false) := by
  have hm : Measurable (observe C) := measurable_observe.comp measurable_prodMk_left
  have hp : Measurable fun x : ℝ => (x,true) := measurable_id.prodMk measurable_const
  have h₁ : (P.restrict (Iic (C : EReal))).map (observe C) = failureLaw a N C := by
    have h₂ : (P.restrict (Iic (C : EReal))).map (observe C) = ((P.restrict (Iic (C : EReal))).map EReal.toReal).map fun x => (x,true) := by
      rw [Measure.map_map hp measurable_ereal_toReal]
      refine Measure.map_congr ((ae_restrict_mem measurableSet_Iic).mono fun x hx => ?_)
      exact ite_eq_left hx
    rw [h₂,failure_times_eq ha hP hC hq,Measure.map_map hp measurable_fst]
    rfl
  have h₂ : (P.restrict (Iic (C : EReal))ᶜ).map (observe C) = expNeg (through a N C) • Measure.dirac (C,false) := by
    have h₃ : (P.restrict (Iic (C : EReal))ᶜ).map (observe C) = (P.restrict (Iic (C : EReal))ᶜ).map fun _ => (C,false) :=
      Measure.map_congr ((ae_restrict_mem measurableSet_Iic.compl).mono fun x hx => ite_eq_right hx)
    rw [h₃,Measure.map_const,Measure.restrict_apply_univ,compl_Iic,hP.1]
  rw [← h₁,← h₂,← Measure.map_add _ _ hm,Measure.restrict_add_restrict_compl measurableSet_Iic]

end NonparametricBayes.CensoredLaws

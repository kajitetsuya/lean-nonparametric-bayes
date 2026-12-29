/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CensoredLaws
public import NonparametricBayes.Survival.CensoredPicks

/-! # Survival factors of censored observations
GV (2017), Section 13.4, pp. 409–412. The law of a censored observation is its bare law times a survival factor. The factor is exp(-R), where R is the integral of the jump sizes over the times at which the observation is at risk and does not fail.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.SurvivalWeights
open FinitePoisson HazardSums CensoredLaws PoissonPicks CensoredPicks

variable {Y : Type*} [MeasurableSpace Y] {a : ℝ × Y → ℝ≥0∞}

theorem measurable_upto (ha : Measurable a) (t : ℝ) : Measurable ({z : ℝ × Y | z.1 ≤ t}.indicator a) := ha.indicator (measurableSet_upto t)

/-- The sum of the jumps before t is the supremum of the sums through the rational times before t. -/
theorem before_eq (ha : Measurable a) (N : Measure (ℝ × Y)) (t : ℝ) : before a N t = ⨆ q : ℚ,
    if (q : ℝ) < t then through a N q else 0 := by
  refine le_antisymm ?_ (iSup_le fun q => ?_)
  · obtain ⟨q,hq',hq,hr₂⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto Rat.cast_mono t
    have hq (n : ℕ) : (q n : ℝ) < t := hq n
    let r (n : ℕ) : ℝ := (q n : ℝ)
    have hr : Monotone r := Rat.cast_mono.comp hq'.monotone
    have h₁ (z : ℝ × Y) : {z : ℝ × Y | z.1 < t}.indicator a z = ⨆ n, {z : ℝ × Y | z.1 ≤ r n}.indicator a z := by
      by_cases hz : z.1 < t
      · rw [indicator_of_mem (s := {z : ℝ × Y | z.1 < t}) hz]
        refine le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ _)
        obtain ⟨n,hn⟩ := (hr₂.eventually (lt_mem_nhds hz)).exists
        exact le_iSup_of_le n (indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ r n}) hn.le a).ge
      · rw [indicator_of_notMem (s := {z : ℝ × Y | z.1 < t}) hz]
        refine (ENNReal.iSup_eq_zero.mpr fun n => indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ r n}) (fun h => hz ?_) a).symm
        exact lt_of_le_of_lt h (hq n)
    have hm : Monotone fun n => {z : ℝ × Y | z.1 ≤ r n}.indicator a := fun m n h z => indicator_le_indicator_of_subset (s := {z : ℝ × Y | z.1 ≤ r m}) (t := {z : ℝ × Y | z.1 ≤ r n}) (fun z (hz : z.1 ≤ r m) => hz.trans (hr h)) (fun _ => zero_le) z
    rw [before,lintegral_congr h₁,lintegral_iSup (fun n => measurable_upto ha _) hm]
    refine iSup_le fun n => le_iSup_of_le (q n) ?_
    rw [ite_eq_left (hq n)]
    exact le_rfl
  · split_ifs with h
    · exact lintegral_mono fun z => indicator_le_indicator_of_subset (s := {z : ℝ × Y | z.1 ≤ (q : ℝ)}) (t := {z : ℝ × Y | z.1 < t}) (fun z (hz : z.1 ≤ (q : ℝ)) => lt_of_le_of_lt hz h) (fun _ => zero_le) z
    · exact zero_le

theorem measurable_through (ha : Measurable a) (t : ℝ) : Measurable fun N : Measure (ℝ × Y) => through a N t := Measure.measurable_lintegral (measurable_upto ha t)

theorem measurable_before_joint (ha : Measurable a) : Measurable fun p : ℝ × Measure (ℝ × Y) => before a p.2 p.1 := by
  simp_rw [before_eq ha]
  exact Measurable.iSup fun q => Measurable.ite (measurableSet_lt measurable_const measurable_fst) ((measurable_through ha q).comp measurable_snd) measurable_const

open Classical in
/-- The survival factor of an observation with the censoring time C. It is zero if the failure time exceeds C. -/
def factor (a : ℝ × Y → ℝ≥0∞) (C : ℝ) (p : (ℝ × Bool) × Measure (ℝ × Y)) : ℝ≥0∞ :=
  if p.1.2 = true then if p.1.1 ≤ C then expNeg (before a p.2 p.1.1) else 0 else expNeg (through a p.2 C)

theorem measurable_factor (ha : Measurable a) (C : ℝ) : Measurable (factor a C) := by
  classical
  have h₁ : Measurable fun p : (ℝ × Bool) × Measure (ℝ × Y) => expNeg (before a p.2 p.1.1) := measurable_expNeg.comp ((measurable_before_joint ha).comp (measurable_fst.fst.prodMk measurable_snd))
  exact Measurable.ite (measurable_fst.snd (measurableSet_singleton true)) (Measurable.ite (measurableSet_le measurable_fst.fst measurable_const) h₁ measurable_const) (measurable_expNeg.comp ((measurable_through ha C).comp measurable_snd))

/-- The observation d is at risk at the time x and does not fail there. -/
def AtRisk (d : ℝ × Bool) (x : ℝ) : Prop := x < d.1 ∨ x = d.1 ∧ d.2 = false

theorem measurableSet_atRisk : MeasurableSet {p : (ℝ × Bool) × ℝ | AtRisk p.1 p.2} :=
  (measurableSet_lt measurable_snd measurable_fst.fst).union ((measurableSet_eq_fun measurable_snd measurable_fst.fst).inter (measurable_fst.snd (measurableSet_singleton false)))

open Classical in
/-- The jump sizes at the times at which the observation is at risk and does not fail. -/
def riskSize (a : ℝ × Y → ℝ≥0∞) (d : ℝ × Bool) (z : ℝ × Y) : ℝ≥0∞ := if AtRisk d z.1 then a z else 0

theorem factor_eq {C : ℝ} {d : ℝ × Bool} (h₁ : d.2 = true → d.1 ≤ C) (h₂ : d.2 = false → d.1 = C) (N : Measure (ℝ × Y)) : factor a C (d,N) = expNeg (∫⁻ z, riskSize a d z ∂N) := by
  classical
  obtain ⟨t,e⟩ := d
  cases e with
  | true =>
    have h : riskSize a (t,true) = {z : ℝ × Y | z.1 < t}.indicator a := by
      funext z
      simp [riskSize,AtRisk,indicator_apply]
    rw [h]
    simp only [factor,ite_true]
    rw [ite_eq_left (h₁ rfl)]
    rfl
  | false =>
    have h : riskSize a (t,false) = {z : ℝ × Y | z.1 ≤ t}.indicator a := by
      funext z
      simp [riskSize,AtRisk,indicator_apply,le_iff_lt_or_eq]
    have h₃ : t = C := h₂ rfl
    rw [h,h₃]
    simp only [factor,Bool.false_eq_true,ite_false]
    rfl

/-- The probability of a failure at a point, for failures up to the censoring time. -/
def hazard (a : ℝ × Y → ℝ≥0∞) (C : ℝ) (z : ℝ × Y) : ℝ≥0 := ({z : ℝ × Y | z.1 ≤ C}.indicator (chance a) z).toNNReal

theorem measurable_hazard (ha : Measurable a) (C : ℝ) : Measurable (hazard a C) := ((measurable_chance ha).indicator (measurableSet_upto C)).ennreal_toNNReal

omit [MeasurableSpace Y] in
theorem coe_hazard (C : ℝ) (z : ℝ × Y) : (hazard a C z : ℝ≥0∞) = {z : ℝ × Y | z.1 ≤ C}.indicator (chance a) z :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top ((indicator_le_self _ _ _).trans (chance_le_one z)))

/-- The law of a censored observation is the bare law times the survival factor. -/
theorem lintegral_bare_eq (ha : Measurable a) {N : Measure (ℝ × Y)} [SFinite N] {P : Measure EReal}
    [IsProbabilityMeasure P] {C : ℝ} (hP : HasSurvival a N P C)
    (hC : failures a N C+expNeg (through a N C) = 1) (hq : ∀ q : ℚ, failures a N q+expNeg (through a N q) = 1) (hs : size (hazard a C) N < ⊤) {f : ℝ × Bool → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, factor a C (x,N)*f x ∂bare (measurable_hazard ha C) C N = ∫⁻ x, f x ∂P.map (observe C) := by
  classical
  have hF : Measurable fun x : ℝ × Bool => factor a C (x,N) := (measurable_factor ha C).comp measurable_prodMk_right
  have hG : Measurable fun x : ℝ × Bool => factor a C (x,N)*f x := hF.mul hf
  have hp : Measurable fun z : ℝ × Y => (z.1,true) := measurable_fst.prodMk measurable_const
  have hr : Measurable ({z : ℝ × Y | z.1 ≤ C}.indicator fun z => expNeg (before a N z.1)*chance a z) := (measurable_rate ha N).indicator (measurableSet_upto C)
  have hG' : Measurable fun z : ℝ × Y => factor a C ((z.1,true),N)*f (z.1,true) := hG.comp hp
  have hf' : Measurable fun z : ℝ × Y => f (z.1,true) := hf.comp hp
  rw [map_observe_eq_failureLaw ha hP hC hq,lintegral_bare _ _ _ hG,lintegral_sized _ hs hG',
      lintegral_add_measure,lintegral_smul_measure,lintegral_dirac' _ hf,failureLaw,lintegral_map hf
        hp,lintegral_withDensity_eq_lintegral_mul _ hr hf',add_comm]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [coe_hazard,Pi.mul_apply]
  by_cases hz : z.1 ≤ C
  · rw [indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ C}) hz,indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ C}) hz]
    simp only [factor,ite_true]
    rw [ite_eq_left hz,← mul_assoc,mul_comm (chance a z)]
  · rw [indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ C}) hz,indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ C}) hz,zero_mul,zero_mul]

end NonparametricBayes.SurvivalWeights

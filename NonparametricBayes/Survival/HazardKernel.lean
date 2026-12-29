/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalPosterior
public import Mathlib.MeasureTheory.Function.Floor

/-! # The law of a survival time given a random hazard
GV (2017), Section 13.4, pp. 406–409, and (13.27), p. 423. For a measure N on pairs of a time and a mark, and for a multiplier e, there is a law on the extended real line with the survival function exp(-e A(t)), where A(t) is the sum of the jump sizes a(x,y) over the points with x ≤ t. The law is a kernel in (e,N). A defect of the total mass is placed at infinity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.HazardKernel
open FinitePoisson HazardSums CensoredLaws PoissonPicks SurvivalWeights SurvivalDraw SurvivalPosterior

variable {Y : Type*} [MeasurableSpace Y] {a : ℝ × Y → ℝ≥0∞}

/-- The jump sizes with the multiplier e. -/
def scaled (e : ℝ≥0) (a : ℝ × Y → ℝ≥0∞) (z : ℝ × Y) : ℝ≥0∞ := e*a z

theorem measurable_scaled (ha : Measurable a) (e : ℝ≥0) : Measurable (scaled e a) := ha.const_mul _

theorem before_scaled_eq (ha : Measurable a) (e : ℝ≥0) (N : Measure (ℝ × Y)) (t : ℝ) :
    before (scaled e a) N t = e*before a N t := by
  have h : Measurable ({z : ℝ × Y | z.1 < t}.indicator a) := ha.indicator (measurableSet_lt measurable_fst measurable_const)
  rw [before,before,← lintegral_const_mul _ h]
  refine lintegral_congr fun z => ?_
  by_cases hz : z.1 < t
  · simp only [indicator_of_mem (s := {z : ℝ × Y | z.1 < t}) hz,scaled]
  · simp only [indicator_of_notMem (s := {z : ℝ × Y | z.1 < t}) hz,mul_zero]

theorem through_scaled_eq (ha : Measurable a) (e : ℝ≥0) (N : Measure (ℝ × Y)) (t : ℝ) :
    through (scaled e a) N t = e*through a N t := by
  rw [through,through,← lintegral_const_mul _ (measurable_upto ha t)]
  refine lintegral_congr fun z => ?_
  by_cases hz : z.1 ≤ t
  · simp only [indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ t}) hz,scaled]
  · simp only [indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ t}) hz,mul_zero]

omit [MeasurableSpace Y] in
/-- A multiplier increases the failure probability at most by a constant factor. -/
theorem chance_scaled_le (e : ℝ≥0) (z : ℝ × Y) : chance (scaled e a) z ≤ (⌈e⌉₊ : ℝ≥0∞)*chance a z := by
  have h₁ (k : ℕ) (x : ℝ≥0∞) : 1-expNeg (k*x) ≤ k*(1-expNeg x) := by
    induction k with
    | zero => simp [expNeg_zero]
    | succ k ih =>
      have h₂ : expNeg (((k+1 : ℕ) : ℝ≥0∞)*x) = expNeg (k*x)*expNeg x := by rw [Nat.cast_succ,add_mul,one_mul,expNeg_add]
      rw [h₂,Nat.cast_succ,add_mul,one_mul]
      refine tsub_le_iff_right.mpr ?_
      have h₃ : 1 ≤ k*(1-expNeg x)+expNeg (k*x) := tsub_le_iff_right.mp ih
      have h₄ : 1-expNeg x+expNeg x = 1 := tsub_add_cancel_of_le (expNeg_le_one x)
      calc (1 : ℝ≥0∞) ≤ k*(1-expNeg x)+expNeg (k*x)*1 := by rw [mul_one]; exact h₃
        _ = k*(1-expNeg x)+(expNeg (k*x)*(1-expNeg x)+expNeg (k*x)*expNeg x) := by rw [← mul_add,h₄]
        _ ≤ k*(1-expNeg x)+(1*(1-expNeg x)+expNeg (k*x)*expNeg x) := by gcongr; exact expNeg_le_one _
        _ = _ := by rw [one_mul,add_assoc]
  refine le_trans (tsub_le_tsub_left ?_ 1) (h₁ ⌈e⌉₊ (a z))
  have h₂ : (e : ℝ≥0∞) ≤ (⌈e⌉₊ : ℝ≥0∞) := by exact_mod_cast Nat.le_ceil e
  obtain ⟨r,hr⟩ := le_iff_exists_add.mp h₂
  rw [scaled,hr,add_mul,expNeg_add]
  exact mul_le_of_le_one_right' (expNeg_le_one _)

/-- The failure probabilities at the points in one time slice. -/
def slice (a : ℝ × Y → ℝ≥0∞) (j : ℕ) (z : ℝ × Y) : ℝ≥0 := by
  classical exact if ⌈z.1⌉₊ = j then (chance a z).toNNReal else 0

theorem measurable_slice (ha : Measurable a) (j : ℕ) : Measurable (slice a j) := by
  classical
  exact Measurable.ite ((Nat.measurable_ceil.comp measurable_fst) (measurableSet_singleton j)) (measurable_chance ha).ennreal_toNNReal measurable_const

omit [MeasurableSpace Y] in
theorem tsum_slice_eq_chance (z : ℝ × Y) : ∑' j, (slice a j z : ℝ≥0∞) = chance a z := by
  classical
  rw [tsum_eq_single ⌈z.1⌉₊ fun j hj => by rw [slice,ite_eq_right hj.symm,ENNReal.coe_zero],slice,ite_eq_left rfl]
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one z))

omit [MeasurableSpace Y] in
theorem slice_le (j : ℕ) (z : ℝ × Y) : (slice a j z : ℝ≥0∞) ≤ {z : ℝ × Y | z.1 ≤ (j : ℝ)}.indicator (chance a) z := by
  classical
  by_cases h : ⌈z.1⌉₊ = j
  · have h₁ : z.1 ≤ (j : ℝ) := h ▸ Nat.le_ceil z.1
    rw [indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ (j : ℝ)}) h₁,slice,ite_eq_left h]
    exact ENNReal.coe_toNNReal_le_self
  · rw [slice,ite_eq_right h,ENNReal.coe_zero]
    exact zero_le

/-- The expected number of failures at the points, as a kernel in the measure N. -/
def base (ha : Measurable a) : Kernel (Measure (ℝ × Y)) (ℝ × Y) := Kernel.sum fun j => sized (measurable_slice ha j)

instance (ha : Measurable a) : IsSFiniteKernel (base ha) := by unfold base; infer_instance

/-- The measure N has finite failure masses in all time slices. -/
def Tame (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) : Prop := ∀ j, size (slice a j) N < ⊤

theorem measurableSet_tame (ha : Measurable a) : MeasurableSet {N | Tame a N} := by
  have h : {N : Measure (ℝ × Y) | Tame a N} = ⋂ j, {N | size (slice a j) N < ⊤} := by
    ext N
    simp only [mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun j => measurableSet_lt (measurable_size (measurable_slice ha j)) measurable_const

theorem lintegral_base (ha : Measurable a) {N : Measure (ℝ × Y)} (hN : Tame a N) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂base ha N = ∫⁻ z, chance a z*f z ∂N := by
  rw [base,Kernel.sum_apply,lintegral_sum_measure]
  simp_rw [fun j => lintegral_sized (measurable_slice ha j) (hN j) hf]
  have h (j : ℕ) : Measurable fun z => (slice a j z : ℝ≥0∞)*f z := (measurable_slice ha j).coe_nnreal_ennreal.mul hf
  rw [← lintegral_tsum fun j => (h j).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.tsum_mul_right,tsum_slice_eq_chance]

/-- The density of the failure times. -/
def failureDensity (a : ℝ × Y → ℝ≥0∞) (p : ℝ≥0 × Measure (ℝ × Y)) (z : ℝ × Y) : ℝ≥0∞ := expNeg (p.1*before a p.2 z.1)*(chance (scaled p.1 a) z/chance a z)

theorem measurable_failureDensity (ha : Measurable a) : Measurable fun q : (ℝ≥0 × Measure (ℝ × Y)) × (ℝ × Y) => failureDensity a q.1 q.2 := by
  have h₁ : Measurable fun q : (ℝ≥0 × Measure (ℝ × Y)) × (ℝ × Y) => (q.1.1 : ℝ≥0∞) := measurable_fst.fst.coe_nnreal_ennreal
  have h₂ : Measurable fun q : (ℝ≥0 × Measure (ℝ × Y)) × (ℝ × Y) => before a q.1.2 q.2.1 := (measurable_before_joint ha).comp (measurable_snd.fst.prodMk measurable_fst.snd)
  have h₃ : Measurable fun q : (ℝ≥0 × Measure (ℝ × Y)) × (ℝ × Y) => chance (scaled q.1.1 a) q.2 := measurable_const.sub (measurable_expNeg.comp (h₁.mul (ha.comp measurable_snd)))
  exact (measurable_expNeg.comp (h₁.mul h₂)).mul (h₃.div ((measurable_chance ha).comp measurable_snd))

/-- The law of the failure times on the real line, which can have a mass less than one. -/
def failureTimes (ha : Measurable a) : Kernel (ℝ≥0 × Measure (ℝ × Y)) ℝ := (((base ha).comap Prod.snd measurable_snd).withDensity (failureDensity a)).map Prod.fst

theorem chance_mul_failureDensity_eq_expNeg (ha : Measurable a) (e : ℝ≥0) (N : Measure (ℝ × Y))
    (z : ℝ × Y) : chance a z*failureDensity a (e,N) z =
      expNeg (before (scaled e a) N z.1)*chance (scaled e a) z := by
  rw [before_scaled_eq ha]
  change chance a z*(expNeg (e*before a N z.1)*(chance (scaled e a) z/chance a z)) = _
  rw [mul_left_comm]
  congr 1
  by_cases h₀ : chance a z = 0
  · have h₂ := chance_scaled_le (a := a) e z
    rw [h₀,mul_zero] at h₂
    rw [h₀,zero_mul,le_antisymm h₂ zero_le]
  · exact ENNReal.mul_div_cancel h₀ (ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one z))

theorem failureTimes_apply (ha : Measurable a) (p : ℝ≥0 × Measure (ℝ × Y)) {A : Set ℝ} (hA : MeasurableSet A) : failureTimes ha p A = ∫⁻ z, (Prod.fst ⁻¹' A : Set (ℝ × Y)).indicator (failureDensity a p) z ∂base ha p.2 := by
  rw [failureTimes,Kernel.map_apply' _ measurable_fst _ hA,Kernel.withDensity_apply' _ (measurable_failureDensity ha),← lintegral_indicator (measurable_fst hA)]
  rfl

theorem measurable_section {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V] {f : T → U → V} (h : Measurable fun q : T × U => f q.1 q.2) (x : T) : Measurable (f x) := h.comp measurable_prodMk_left

theorem mul_indicator {T : Type*} (s : Set T) {c f g : T → ℝ≥0∞} (h : ∀ z, c z*f z = g z) (z : T) : c z*s.indicator f z = s.indicator g z := by
  by_cases hz : z ∈ s
  · rw [indicator_of_mem hz,indicator_of_mem hz,h]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]

theorem measure_failureTimes_Iic_eq_failures (ha : Measurable a) (e : ℝ≥0) {N : Measure (ℝ × Y)}
    (hN : Tame a N) (t : ℝ) : failureTimes ha (e,N) (Iic t) = failures (scaled e a) N t := by
  have h₁ : Measurable (failureDensity a (e,N)) := measurable_section (measurable_failureDensity ha) (e,N)
  have h₂ : Measurable ((Prod.fst ⁻¹' Iic t : Set (ℝ × Y)).indicator (failureDensity a (e,N))) := h₁.indicator (measurable_fst measurableSet_Iic)
  have h₃ := lintegral_base ha hN h₂
  have h₄ := failureTimes_apply ha (e,N) (measurableSet_Iic (a := t))
  have h₅ : ∫⁻ z, chance a z*(Prod.fst ⁻¹' Iic t : Set (ℝ × Y)).indicator (failureDensity a (e,N)) z ∂N = ∫⁻ z, (Prod.fst ⁻¹' Iic t : Set (ℝ × Y)).indicator (fun z => expNeg (before (scaled e a) N z.1)*chance (scaled e a) z) z ∂N :=
    lintegral_congr fun z => mul_indicator _ (chance_mul_failureDensity_eq_expNeg ha e N) z
  exact h₄.trans (h₃.trans h₅)

open Classical in
/-- The law of a survival time with the survival function exp(-e A(t)). -/
def hazardLaw (ha : Measurable a) : Kernel (ℝ≥0 × Measure (ℝ × Y)) EReal where
  toFun p := if failureTimes ha p univ ≤ 1 then (failureTimes ha p).map Real.toEReal+(1-failureTimes ha p univ) • (Measure.dirac ⊤ : Measure EReal) else (Measure.dirac ⊤ : Measure EReal)
  measurable' := by
    have hu : Measurable fun p => failureTimes ha p univ := (failureTimes ha).measurable_coe .univ
    refine Measurable.ite (measurableSet_le hu measurable_const) ?_ measurable_const
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h₁ (p : ℝ≥0 × Measure (ℝ × Y)) : ((failureTimes ha p).map Real.toEReal+(1-failureTimes ha p univ) • (Measure.dirac ⊤ : Measure EReal)) A = failureTimes ha p (Real.toEReal ⁻¹' A)+(1-failureTimes ha p univ)*(Measure.dirac ⊤ : Measure EReal) A := by
      rw [add_apply,Measure.map_apply measurable_coe_real_ereal hA,smul_apply,smul_eq_mul]
    simp_rw [h₁]
    exact ((failureTimes ha).measurable_coe (measurable_coe_real_ereal hA)).add ((measurable_const.sub hu).mul_const _)

theorem hazardLaw_eq_map_failureTimes (ha : Measurable a) {p : ℝ≥0 × Measure (ℝ × Y)}
    (h : failureTimes ha p univ ≤ 1) : hazardLaw ha p =
      (failureTimes ha p).map Real.toEReal+(1-failureTimes ha p univ) • Measure.dirac ⊤ := by
  classical
  exact ite_eq_left h

theorem hazardLaw_of_not (ha : Measurable a) {p : ℝ≥0 × Measure (ℝ × Y)} (h : ¬failureTimes ha p univ ≤ 1) : hazardLaw ha p = Measure.dirac ⊤ := by
  classical
  exact ite_eq_right h

instance (ha : Measurable a) : IsMarkovKernel (hazardLaw ha) := ⟨fun p => by
  by_cases h : failureTimes ha p univ ≤ 1
  · rw [hazardLaw_eq_map_failureTimes ha h]
    refine ⟨?_⟩
    rw [add_apply,Measure.map_apply measurable_coe_real_ereal .univ,preimage_univ,smul_apply,smul_eq_mul,measure_univ (μ := (Measure.dirac ⊤ : Measure EReal)),mul_one]
    exact add_tsub_cancel_of_le h
  · rw [hazardLaw_of_not ha h]
    infer_instance⟩

/-- The survival function is exp(-e A(t)) at every time at which the failure masses add up. -/
theorem measure_hazardLaw_Ioi_eq_expNeg (ha : Measurable a) {e : ℝ≥0} {N : Measure (ℝ × Y)}
    (hN : Tame a N) (hq : ∀ k : ℕ, failures (scaled e a) N k+expNeg (through (scaled e a) N k) = 1)
      {t : ℝ} (ht : failures (scaled e a) N t+expNeg (through (scaled e a) N t) = 1) :
    hazardLaw ha (e,N) (Ioi (t : EReal)) = expNeg (through (scaled e a) N t) := by
  have h₁ : failureTimes ha (e,N) univ ≤ 1 := by
    have h₂ : (univ : Set ℝ) = ⋃ k : ℕ, Iic (k : ℝ) := (eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge x)).symm
    have h₃ : Monotone fun k : ℕ => Iic (k : ℝ) := fun i j h => Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
    rw [h₂,h₃.measure_iUnion]
    refine iSup_le fun k => ?_
    rw [measure_failureTimes_Iic_eq_failures ha e hN]
    exact le_self_add.trans (hq k).le
  have h₂ := prob_add_prob_compl (μ := hazardLaw ha (e,N)) (measurableSet_Iic (a := (t : EReal)))
  have h₃ : hazardLaw ha (e,N) (Iic (t : EReal)) = failures (scaled e a) N t := by
    have h₄ : Real.toEReal ⁻¹' Iic (t : EReal) = Iic t := by
      ext x
      exact EReal.coe_le_coe_iff
    have h₅ : (⊤ : EReal) ∉ Iic (t : EReal) := fun h => EReal.coe_ne_top t (top_le_iff.mp h)
    rw [hazardLaw_eq_map_failureTimes ha h₁,add_apply,
        Measure.map_apply measurable_coe_real_ereal
          measurableSet_Iic,h₄,measure_failureTimes_Iic_eq_failures ha e
            hN,smul_apply,Measure.dirac_apply' _ measurableSet_Iic,indicator_of_notMem
              h₅,smul_zero,add_zero]
  rw [compl_Iic,h₃,← ht] at h₂
  have h₆ : failures (scaled e a) N t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans ht.le)
  exact (ENNReal.add_right_inj h₆).mp h₂

end NonparametricBayes.HazardKernel

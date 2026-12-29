/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PoissonProcess
public import NonparametricBayes.SpeciesSampling.MeasureLaplace

/-! # The hazard representation of a discrete survival function
GV (2017), Section 13.4, pp. 404–406. A point (x,y) of a measure N is a jump at the time x of the negative log survival function. The jump size is a(x,y). If the points have different times, then the mass that the survival distribution puts on a jump time x is the survival function just before x, times one minus exp(-a(x,y)). The sum of these masses up to a time t is one minus the survival function at t. This holds almost surely for a Poisson process whose intensity has no mass at a fixed time, even if there are infinitely many jumps in bounded intervals.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.HazardSums
open FinitePoisson

variable {Y : Type*} [MeasurableSpace Y] {a : ℝ × Y → ℝ≥0∞}

/-- The sum of the jump sizes before a time. -/
def before (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) (x : ℝ) : ℝ≥0∞ := ∫⁻ z, {z : ℝ × Y | z.1 < x}.indicator a z ∂N

/-- The sum of the jump sizes up to a time and at this time. -/
def through (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) (t : ℝ) : ℝ≥0∞ := ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator a z ∂N

/-- The probability of a jump at a point, given survival until its time. -/
def chance (a : ℝ × Y → ℝ≥0∞) (z : ℝ × Y) : ℝ≥0∞ := 1-expNeg (a z)

/-- The sum of the masses of the jump times up to a time. -/
def failures (a : ℝ × Y → ℝ≥0∞) (N : Measure (ℝ × Y)) (t : ℝ) : ℝ≥0∞ := ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (fun z => expNeg (before a N z.1)*chance a z) z ∂N

theorem measurable_chance (ha : Measurable a) : Measurable (chance a) := measurable_const.sub (measurable_expNeg.comp ha)

omit [MeasurableSpace Y] in
theorem chance_le_one (z : ℝ × Y) : chance a z ≤ 1 := tsub_le_self

theorem measurableSet_upto (t : ℝ) : MeasurableSet {z : ℝ × Y | z.1 ≤ t} := measurableSet_le measurable_fst measurable_const

/-- The telescoping sum for finitely many jumps at different times. -/
theorem sum_expNeg_eq_one {I : Type*} [DecidableEq I] (x : I → ℝ) (hx : Function.Injective x)
    (b : I → ℝ≥0∞) (s : Finset I) :
    ∑ i ∈ s, expNeg (∑ j ∈ s with x j < x i, b j)*(1-expNeg (b i))+expNeg (∑ i ∈ s, b i) = 1 := by
  induction s using Finset.induction_on_max_value x with
  | empty => simp [expNeg_zero]
  | insert m s hm hs ih =>
    have h₁ : ∀ i ∈ s, x i < x m := fun i hi => lt_of_le_of_ne (hs i hi) fun h => hm (hx h ▸ hi)
    have h₂ : ∀ i ∈ s, expNeg (∑ j ∈ insert m s with x j < x i, b j) = expNeg (∑ j ∈ s with x j < x i, b j) := fun i hi => by
      rw [Finset.filter_insert,ite_eq_right (not_lt.mpr (hs i hi))]
    have h₃ : (insert m s).filter (fun j => x j < x m) = s := by
      rw [Finset.filter_insert,ite_eq_right (lt_irrefl _)]
      exact Finset.filter_true_of_mem h₁
    have h₅ : ∑ i ∈ s, expNeg (∑ j ∈ insert m s with x j < x i, b j)*(1-expNeg (b i)) = ∑ i ∈ s, expNeg (∑ j ∈ s with x j < x i, b j)*(1-expNeg (b i)) := Finset.sum_congr rfl fun i hi => by rw [h₂ i hi]
    rw [Finset.sum_insert hm,h₃,Finset.sum_insert hm,expNeg_add,h₅]
    have h₄ : expNeg (∑ i ∈ s, b i)*(1-expNeg (b m))+expNeg (b m)*expNeg (∑ i ∈ s, b i) = expNeg (∑ i ∈ s, b i) := by
      rw [mul_comm (expNeg (b m)),← mul_add,tsub_add_cancel_of_le (expNeg_le_one _),mul_one]
    rw [add_right_comm,h₄,add_comm]
    exact ih

/-- The identity for a measure with finitely many points at different times. -/
theorem finite_identity_eq_one (ha : Measurable a) {k : ℕ} (y : Fin k → ℝ × Y)
    (hy : Function.Injective fun i => (y i).1) (t : ℝ) :
      failures a (points y) t+expNeg (through a (points y) t) = 1 := by
  classical
  have h₁ (x : ℝ) : before a (points y) x = ∑ j with (y j).1 < x, a (y j) := by
    rw [before,lintegral_points y (ha.indicator (measurableSet_lt measurable_fst measurable_const)),Finset.sum_filter]
    rfl
  have h₂ : through a (points y) t = ∑ j with (y j).1 ≤ t, a (y j) := by
    rw [through,lintegral_points y (ha.indicator (measurableSet_upto t)),Finset.sum_filter]
    rfl
  have hm : Measurable fun z : ℝ × Y => expNeg (before a (points y) z.1)*chance a z := by
    simp_rw [h₁,Finset.sum_filter]
    refine (measurable_expNeg.comp (Finset.measurable_fun_sum _ fun j _ => ?_)).mul (measurable_chance ha)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const measurable_const
  have h₃ : failures a (points y) t = ∑ i with (y i).1 ≤ t, expNeg (∑ j ∈ Finset.univ.filter (fun j => (y j).1 ≤ t) with (y j).1 < (y i).1, a (y j))*(1-expNeg (a (y i))) := by
    rw [failures,lintegral_points y (hm.indicator (measurableSet_upto t)),Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (y i).1 ≤ t
    · rw [indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ t}) hi,ite_eq_left hi,h₁,Finset.filter_filter]
      congr 3
      exact Finset.filter_congr fun j _ => (⟨fun h => ⟨h.le.trans hi,h⟩,fun h => h.2⟩ : (y j).1 < (y i).1 ↔ (y j).1 ≤ t ∧ (y j).1 < (y i).1)
    · rw [indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ t}) hi,ite_eq_right hi]
  rw [h₂,h₃]
  exact sum_expNeg_eq_one (fun i => (y i).1) hy (fun i => a (y i)) _

/-- The identity passes to a sum of finite measures if the expected number of failures is finite. -/
theorem sum_eq_one (ha : Measurable a) {ω : ℕ → Measure (ℝ × Y)} (hω : ∀ n, ω n univ < ⊤) (t : ℝ)
    (h : ∀ m, failures a (∑ n ∈ Finset.range m, ω n) t+expNeg (through a (∑ n ∈ Finset.range m, ω n) t) = 1)
    (hf : ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂Measure.sum ω ≠ ⊤) :
    failures a (Measure.sum ω) t+expNeg (through a (Measure.sum ω) t) = 1 := by
  have hfin (n : ℕ) : IsFiniteMeasure (ω n) := ⟨hω n⟩
  let N := Measure.sum ω
  let M (m : ℕ) : Measure (ℝ × Y) := ∑ n ∈ Finset.range m, ω n
  let p : ℝ × Y → ℝ≥0∞ := {z : ℝ × Y | z.1 ≤ t}.indicator (chance a)
  have hp : Measurable p := (measurable_chance ha).indicator (measurableSet_upto t)
  have hl {g : ℝ × Y → ℝ≥0∞} : Tendsto (fun m => ∫⁻ z, g z ∂M m) atTop (𝓝 (∫⁻ z, g z ∂N)) := by
    simp_rw [M,N,lintegral_finsetSum_measure,lintegral_sum_measure]
    exact ENNReal.tendsto_nat_tsum _
  have hb (L : Measure (ℝ × Y)) [SFinite L] : Measurable fun z : ℝ × Y => expNeg (before a L z.1) := by
    have h₁ : Measurable fun q : (ℝ × Y) × (ℝ × Y) => {z : ℝ × Y | z.1 < q.1.1}.indicator a q.2 :=
      Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst) (ha.comp measurable_snd) measurable_const
    exact measurable_expNeg.comp h₁.lintegral_prod_right'
  have hq (L : Measure (ℝ × Y)) : failures a L t = ∫⁻ z, expNeg (before a L z.1)*p z ∂L := by
    refine lintegral_congr fun z => ?_
    by_cases hz : z.1 ≤ t
    · simp only [p]
      rw [indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ t}) hz,indicator_of_mem (s := {z : ℝ × Y | z.1 ≤ t}) hz]
    · simp only [p]
      rw [indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ t}) hz,indicator_of_notMem (s := {z : ℝ × Y | z.1 ≤ t}) hz,mul_zero]
  have h₁ : Tendsto (fun m => ∫⁻ z, expNeg (before a (M m) z.1)*p z ∂N) atTop (𝓝 (failures a N t)) := by
    rw [hq]
    refine tendsto_lintegral_of_dominated_convergence p (fun m => (hb (M m)).mul hp) (fun m => ae_of_all _ fun z => mul_le_of_le_one_left' (expNeg_le_one _)) hf (ae_of_all _ fun z => ?_)
    refine ENNReal.Tendsto.mul_const ((PoissonProcess.continuous_expNeg.tendsto _).comp hl) (Or.inr ?_)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_le (fun z _ => chance_le_one z) z)
  have h₂ : Tendsto (fun m => ∫⁻ z, p z ∂N-∫⁻ z, p z ∂M m) atTop (𝓝 0) := by
    have h₃ := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ z, p z ∂N)) (hl (g := p)) (Or.inl hf)
    rwa [tsub_self] at h₃
  have h₃ (m : ℕ) : M m ≤ N := by
    refine Measure.le_iff.mpr fun A hA => ?_
    simp only [M,N]
    rw [sum_apply,Measure.sum_apply _ hA]
    exact sum_le_tsum _
  have h₄ (m : ℕ) : failures a (M m) t ≤ ∫⁻ z, expNeg (before a (M m) z.1)*p z ∂N := by
    rw [hq]
    exact lintegral_mono' (h₃ m) le_rfl
  have h₅ (m : ℕ) : ∫⁻ z, expNeg (before a (M m) z.1)*p z ∂N ≤ failures a (M m) t+(∫⁻ z, p z ∂N-∫⁻ z, p z ∂M m) := by
    have h₆ (g : ℝ × Y → ℝ≥0∞) : ∫⁻ z, g z ∂N = ∫⁻ z, g z ∂M m+∑' n, ∫⁻ z, g z ∂ω (n+m) := by
      simp only [M,N]
      rw [lintegral_sum_measure,lintegral_finsetSum_measure]
      exact (Summable.sum_add_tsum_nat_add' (k := m) CompleteLattice.summable).symm
    have h₇ : ∫⁻ z, p z ∂M m ≠ ⊤ := ne_top_of_le_ne_top hf (lintegral_mono' (h₃ m) le_rfl)
    rw [h₆ p,ENNReal.add_sub_cancel_left h₇,h₆,hq]
    gcongr with n z
    exact mul_le_of_le_one_left' (expNeg_le_one _)
  have h₆ : Tendsto (fun m => failures a (M m) t) atTop (𝓝 (failures a N t)) := by
    have h₇ : Tendsto (fun m => ∫⁻ z, expNeg (before a (M m) z.1)*p z ∂N-(∫⁻ z, p z ∂N-∫⁻ z, p z ∂M m)) atTop (𝓝 (failures a N t)) := by
      have h₈ := ENNReal.Tendsto.sub h₁ h₂ (Or.inr ENNReal.zero_ne_top)
      rwa [tsub_zero] at h₈
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₇ h₁ (fun m => tsub_le_iff_right.mpr (h₅ m)) h₄
  have h₇ : Tendsto (fun m => expNeg (through a (M m) t)) atTop (𝓝 (expNeg (through a N t))) := (PoissonProcess.continuous_expNeg.tendsto _).comp hl
  have h₈ := h₆.add h₇
  have h₉ : (fun m => failures a (M m) t+expNeg (through a (M m) t)) = fun _ => 1 := funext h
  rw [h₉] at h₈
  exact tendsto_nhds_unique h₈ tendsto_const_nhds

end NonparametricBayes.HazardSums

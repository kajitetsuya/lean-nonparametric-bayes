/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.Integration

/-! # Stick weights and unallocated mass
GV (2017), Lemma 3.4, p. 31. Breaks are indexed from zero.
No independence hypothesis enters the mean criterion.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NonparametricBayes

/-- Mass left after n breaks. -/
def stickRemainder (v : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (1 - v i)

/-- Mass assigned at the next break. -/
def stickWeight (v : ℕ → ℝ) (n : ℕ) := stickRemainder v n * v n

theorem stickRemainder_succ (v : ℕ → ℝ) (n : ℕ) :
    stickRemainder v (n+1) = stickRemainder v n * (1 - v n) :=
  Finset.prod_range_succ _ _

theorem stick_sum (v : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, stickWeight v j = 1 - stickRemainder v n := by
  induction n with
  | zero => simp [stickRemainder]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, stickRemainder_succ, stickWeight]
    ring

variable {v : ℕ → ℝ}

theorem stickRemainder_mem (hv : ∀ i, v i ∈ Icc 0 1) (n : ℕ) :
    stickRemainder v n ∈ Icc 0 1 := by
  induction n with
  | zero => simp [stickRemainder]
  | succ n ih =>
    rw [stickRemainder_succ]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr (hv n).2),
      (mul_le_of_le_one_right ih.1 (sub_le_self _ (hv n).1)).trans ih.2⟩

theorem stickWeight_nonneg (hv : ∀ i, v i ∈ Icc 0 1) (n : ℕ) :
    0 ≤ stickWeight v n := mul_nonneg (stickRemainder_mem hv n).1 (hv n).1

theorem stickRemainder_antitone (hv : ∀ i, v i ∈ Icc 0 1) : Antitone (stickRemainder v) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [stickRemainder_succ]
  exact mul_le_of_le_one_right (stickRemainder_mem hv n).1 (sub_le_self _ (hv n).1)

theorem stickRemainder_tendsto (hv : ∀ i, v i ∈ Icc 0 1) :
    Tendsto (stickRemainder v) atTop (𝓝 (⨅ n, stickRemainder v n)) :=
  tendsto_atTop_ciInf (stickRemainder_antitone hv)
    ⟨0, forall_mem_range.mpr fun i => (stickRemainder_mem hv i).1⟩

theorem stickWeight_hasSum (hv : ∀ i, v i ∈ Icc 0 1) :
    HasSum (stickWeight v) (1 - ⨅ n, stickRemainder v n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (stickWeight_nonneg hv)]
  simp only [stick_sum]
  exact tendsto_const_nhds.sub (stickRemainder_tendsto hv)

theorem stickWeight_hasSum_one_iff (hv : ∀ i, v i ∈ Icc 0 1) :
    HasSum (stickWeight v) 1 ↔ (⨅ n, stickRemainder v n) = 0 := by
  constructor
  · intro h
    exact sub_eq_self.mp ((stickWeight_hasSum hv).unique h)
  · intro h
    simpa [h] using stickWeight_hasSum hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {V : ℕ → Ω → ℝ}

/-- A pathwise full allocation is equivalent to vanishing expected
remainder. The breaks can be dependent and need only lie in [0,1] a.s. -/
theorem stick_exhaustion_iff (hm : ∀ i, Measurable (V i))
    (hv : ∀ i, ∀ᵐ ω ∂P, V i ω ∈ Icc 0 1) :
    (∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1) ↔
    Tendsto (fun n => ∫ ω, stickRemainder (fun i => V i ω) n ∂P) atTop (𝓝 0) := by
  let r := fun n (ω : Ω) => stickRemainder (fun i => V i ω) n
  let l := fun ω => ⨅ n, r n ω
  have hall := ae_all_iff.mpr hv
  have hr (n) : Measurable (r n) := by
    unfold r stickRemainder
    exact Finset.measurable_prod _ (fun i _ => measurable_const.sub (hm i))
  have hl : Measurable l := Measurable.iInf hr
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 (l ω)) :=
    hall.mono fun _ hw => stickRemainder_tendsto hw
  have hb (n) : ∀ᵐ ω ∂P, ‖r n ω‖ ≤ (1 : ℝ) := by
    filter_upwards [hall] with ω hw
    rw [Real.norm_of_nonneg (stickRemainder_mem hw n).1]
    exact (stickRemainder_mem hw n).2
  have he := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hr n).aestronglyMeasurable) (integrable_const _) hb hlim
  have hll : ∀ᵐ ω ∂P, l ω ∈ Icc 0 1 := by
    filter_upwards [hall,hlim] with ω hw h
    exact isClosed_Icc.mem_of_tendsto h (.of_forall fun n => stickRemainder_mem hw n)
  have hi : Integrable l P := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hl.aestronglyMeasurable
    filter_upwards [hll] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2
  have hn : 0 ≤ᵐ[P] l := hll.mono (fun _ hw => hw.1)
  constructor
  · intro h
    have hz : l =ᵐ[P] 0 := by
      filter_upwards [hall,h] with ω hw hh using (stickWeight_hasSum_one_iff hw).mp hh
    rw [(integral_eq_zero_iff_of_nonneg_ae hn hi).mpr hz] at he
    exact he
  · intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (tendsto_nhds_unique he h)
    filter_upwards [hall,hz] with ω hw hh using (stickWeight_hasSum_one_iff hw).mpr hh

end NonparametricBayes

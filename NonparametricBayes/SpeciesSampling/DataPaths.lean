/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Choices of the data that avoid small sets
Used for Franssen and van der Vaart (2022), Theorem 1. Outer probabilities are used. If countably many sequences of sets have small probabilities, then one can choose a data point for every sample size, so that every sequence of sets is avoided eventually. So countably many sequences that converge to zero in outer probability converge to zero along one choice of the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.DataPaths

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- A sequence of random variables that converges to zero almost surely exceeds a positive bound with small probability. -/
theorem tendsto_exceed [IsFiniteMeasure Q] {D : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (D n))
    (h : ∀ᵐ ω ∂Q, Tendsto (fun n => D n ω) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => Q {ω | ε < D n ω}) atTop (𝓝 0) := by
  have h₁ := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Q) (L := atTop) (A := ∅) MeasurableSet.empty (As := fun n => {ω | ε < D n ω}) (fun n => measurableSet_lt measurable_const (hm n)) (by
    filter_upwards [h] with ω hω
    filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn
    exact iff_of_false (not_lt.mpr hn.le) (notMem_empty ω))
  rwa [measure_empty] at h₁

/-- A choice of the data that avoids countably many small sets. -/
theorem exists_forall_eventually_notMem {J : Type*} [IsProbabilityMeasure Q] [Countable J]
    {bad : J → ℕ → Set Ω} {η : J → ℝ≥0∞} (hη : ∑' j, η j < 1)
      (h : ∀ j, ∀ᶠ n in atTop, Q (bad j n) ≤ η j) :
    ∃ ω : ℕ → Ω, ∀ j, ∀ᶠ n in atTop, ω n ∉ bad j n := by
  classical
  choose K hK using fun j => eventually_atTop.mp (h j)
  have h₁ (n : ℕ) : ∃ ω, ∀ j, K j ≤ n → ω ∉ bad j n := by
    by_contra hc
    push Not at hc
    have h₂ : (univ : Set Ω) ⊆ ⋃ j, if K j ≤ n then bad j n else ∅ := by
      intro ω _
      obtain ⟨j,hj,hj'⟩ := hc ω
      exact mem_iUnion.mpr ⟨j,by rwa [ite_eq_left hj]⟩
    have h₃ := (measure_mono (μ := Q) h₂).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun j => show _ ≤ η j by
      split_ifs with hj
      · exact hK j n hj
      · rw [measure_empty]
        exact zero_le))
    rw [measure_univ] at h₃
    exact h₃.not_gt hη
  choose ω hω using h₁
  exact ⟨ω,fun j => (eventually_ge_atTop (K j)).mono fun n hn => hω n j hn⟩

/-- Countably many sequences that converge to zero in probability converge to zero along a common choice of the data. -/
theorem exists_tendsto_common_path {I : Type*} [IsProbabilityMeasure Q] [Countable I]
    {a : I → ℕ → Ω → ℝ} (h₀ : ∀ i n ω, 0 ≤ a i n ω)
      (h : ∀ i, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q {ω | ε < a i n ω}) atTop (𝓝 0)) :
    ∃ ω : ℕ → Ω, ∀ i, Tendsto (fun n => a i n (ω n)) atTop (𝓝 0) := by
  obtain ⟨η,hη,hs⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero (I × ℕ)
  obtain ⟨ω,hω⟩ :=
      exists_forall_eventually_notMem (Q := Q)
        (bad := fun (q : I × ℕ) n => {ω | 1/((q.2 : ℝ)+1) < a q.1 n ω}) (η := fun q => (η q : ℝ≥0∞))
          hs fun q =>
    (h q.1 (1/((q.2 : ℝ)+1)) (by positivity)).eventually (ge_mem_nhds (by exact_mod_cast hη _))
  refine ⟨ω,fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt hε
  refine (hω (i,l)).mono fun n hn => ?_
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h₀ i n _)]
  exact (not_lt.mp hn).trans_lt hl

/-- The case of two sequences. -/
theorem exists_two_paths [IsProbabilityMeasure Q] {a b : ℕ → Ω → ℝ} (ha : ∀ n ω, 0 ≤ a n ω)
    (hb : ∀ n ω, 0 ≤ b n ω) (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q {ω | ε < a n ω}) atTop (𝓝 0))
      (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q {ω | ε < b n ω}) atTop (𝓝 0)) :
    ∃ ω : ℕ → Ω, Tendsto (fun n => a n (ω n)) atTop (𝓝 0) ∧ Tendsto (fun n => b n (ω n)) atTop (𝓝 0) := by
  obtain ⟨ω,h⟩ :=
      exists_tendsto_common_path (Q := Q) (a := fun i : Bool => bif i then a else b)
        (Bool.rec hb ha) (Bool.rec h₂ h₁)
  exact ⟨ω,h true,h false⟩

end NonparametricBayes.DataPaths
end

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PerfectMaps
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.Marginals

/-! # Weak limits of maps on image spaces and of scaled maps
A weak limit in the sense of outer expectations on a standard Borel space is also a weak limit under the image measures of measurable maps. A factor with limit one in probability does not change a weak limit.
-/
open MeasureTheory EmpiricalProcess Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.WeakTools

/-- Weak limits can be transferred to the image space. The maps `Y n` do not have to be measurable. -/
theorem weakConv_map {Ω Λ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] [∀ n, TopologicalSpace (Λ n)] [∀ n, T2Space (Λ n)] [∀ n, SecondCountableTopology (Λ n)] [∀ n, MeasurableSpace (Λ n)] [∀ n, OpensMeasurableSpace (Λ n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {T : ∀ n, Ω n → Λ n} (hT : ∀ n, Measurable (T n)) {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    {Y : ∀ n, Λ n → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ (fun n ω => Y n (T n ω)) atTop L) : WeakConv (fun n => (μ n).map (T n)) Y atTop L := by
  have (n : ℕ) : IsProbabilityMeasure ((μ n).map (T n)) := (Measure.isProbabilityMeasure_map_iff (hT n).aemeasurable).mpr inferInstance
  refine weakConv_of_forall_isClosed fun F hF => ?_
  simp only [PerfectMaps.map_outer (hT _)]
  exact h.limsup_measure_le_of_isClosed hF

/-- A random factor with limit one in probability does not change a weak limit. -/
theorem weakConv_scale {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    {X : ∀ n, Ω n → D} {r : ∀ n, Ω n → ℝ} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X atTop L) (hr : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < abs (r n ω-1)}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n ω • X n ω) atTop L := by
  refine h.of_distTendstoOuterProb fun ε hε => ?_
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  have h₁ : Tendsto (fun M : ℕ => L {x : D | (M : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
    have h₂ : (⋂ M : ℕ, {x : D | (M : ℝ) ≤ ‖x‖}) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨M,hM⟩ := exists_nat_gt ‖x‖
      exact (hM.trans_le (mem_iInter.mp hx M)).false
    have h₃ := tendsto_measure_iInter_atTop (μ := L) (s := fun M : ℕ => {x : D | (M : ℝ) ≤ ‖x‖}) (fun M => (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet)
      (fun M N hMN x (hx : (N : ℝ) ≤ ‖x‖) => show (M : ℝ) ≤ ‖x‖ from (Nat.cast_le.mpr hMN).trans hx) ⟨0,measure_ne_top _ _⟩
    rwa [h₂,measure_empty] at h₃
  have hη' : 0 < η/2 := ENNReal.half_pos hη.ne'
  obtain ⟨M,hM,hM₁⟩ := ((h₁.eventually (gt_mem_nhds hη')).and (eventually_ge_atTop 1)).exists
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM₁
  have h₄ := eventually_lt_of_limsup_lt ((h.limsup_measure_le_of_isClosed (isClosed_le continuous_const continuous_norm)).trans_lt hM)
  filter_upwards [h₄,(hr (ε/M) (div_pos hε hM₀)).eventually (gt_mem_nhds hη')] with n hn hn'
  refine ((measure_mono fun ω hω => ?_).trans (measure_union_le {ω | (M : ℝ) ≤ ‖X n ω‖} {ω | ε/M < abs (r n ω-1)})).trans ((add_le_add hn.le hn'.le).trans_eq (ENNReal.add_halves η))
  by_contra hc
  rw [mem_union,not_or] at hc
  have h₅ : ‖X n ω‖ < M := not_le.mp hc.1
  have h₆ : abs (r n ω-1) ≤ ε/M := not_lt.mp hc.2
  have h₇ : dist (X n ω) (r n ω • X n ω) = abs (r n ω-1)*‖X n ω‖ := by
    rw [dist_comm,dist_eq_norm,← Real.norm_eq_abs,← norm_smul,sub_smul,one_smul]
  have h₈ : ε < dist (X n ω) (r n ω • X n ω) := hω
  rw [h₇] at h₈
  have h₉ : abs (r n ω-1)*‖X n ω‖ ≤ ε/M*M := mul_le_mul h₆ h₅.le (norm_nonneg _) (by positivity)
  rw [div_mul_cancel₀ _ hM₀.ne'] at h₉
  exact h₉.not_gt h₈

end NonparametricBayes.WeakTools

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.OrthantSupport
public import Mathlib.Probability.CDF

/-! # Kolmogorov–Smirnov neighborhoods
GV (2017), Proposition A.11 and Theorem 4.15, pp. 513 and 73.
The uniform bounds below are strict bounds on the supremum itself.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NonparametricBayes

/-- Lower-orthant KS discrepancy, with all thresholds taken simultaneously. -/
noncomputable def orthantKS {I : Type*} (p q : ProbabilityMeasure (I → ℝ)) : ℝ :=
  ⨆ t : I → ℝ, |(q : Measure (I → ℝ)).real (Iic t) - (p : Measure (I → ℝ)).real (Iic t)|

theorem orthantKS_mem_nhds {I : Type*} [Fintype I] (p : ProbabilityMeasure (I → ℝ))
    (hp : ∀ (i : I) t, (p : Measure (I → ℝ)) {x | x i = t} = 0)
    {ε : ℝ} (he : 0 < ε) : {q | orthantKS p q < ε} ∈ 𝓝 p := by
  have h := (hasContinuityBrackets_real_lowerCuts (g := fun (i : I) x => x i)
    (P := p) (fun i => continuous_apply i) hp).setOf_lt_mem_nhds (half_pos he)
  apply mem_of_superset h
  intro q hq
  exact lt_of_le_of_lt (Real.iSup_le (fun t => (hq _ (mem_range_self t)).le)
    (half_pos he).le) (half_lt_self he)

/-- A finite-dimensional Pólya theorem. The convergence may be along
an arbitrary filter. -/
theorem tendsto_orthantKS {I J : Type*} [Fintype I] {L : Filter J}
    {p : ProbabilityMeasure (I → ℝ)} {q : J → ProbabilityMeasure (I → ℝ)}
    (hp : ∀ (i : I) t, (p : Measure (I → ℝ)) {x | x i = t} = 0)
    (h : Tendsto q L (𝓝 p)) : Tendsto (fun j => orthantKS p (q j)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (orthantKS_mem_nhds p hp he)] with j hj
  have hn : 0 ≤ orthantKS p (q j) := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact hj

/-- In dimension one, ordinary point atomlessness suffices. -/
theorem ks_mem_nhds (p : ProbabilityMeasure ℝ) (hp : ∀ t, (p : Measure ℝ) {t} = 0)
    {ε : ℝ} (he : 0 < ε) :
    {q : ProbabilityMeasure ℝ | (⨆ t, |cdf (q : Measure ℝ) t - cdf (p : Measure ℝ) t|) < ε}
      ∈ 𝓝 p := by
  have h := (hasContinuityBrackets_real_lowerCuts (g := fun _ : Unit => (id : ℝ → ℝ))
    (P := p) (fun _ => continuous_id) (fun _ t => hp t)).setOf_lt_mem_nhds (half_pos he)
  apply mem_of_superset h
  intro q hq
  refine lt_of_le_of_lt (Real.iSup_le (fun t => ?_) (half_pos he).le) (half_lt_self he)
  have ht := hq _ (mem_range_self (fun _ : Unit => t))
  rw [cdf_eq_real, cdf_eq_real]
  simpa [lowerCuts, Iic] using ht.le

theorem IsDirichletProcess.ks_support {α : Measure ℝ} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D) (p : ProbabilityMeasure ℝ)
    (hp : ∀ t, (p : Measure ℝ) {t} = 0) (hs : (p : Measure ℝ).support ⊆ α.support)
    {ε : ℝ} (he : 0 < ε) :
    0 < D {q : ProbabilityMeasure ℝ |
      (⨆ t, |cdf (q : Measure ℝ) t - cdf (p : Measure ℝ) t|) < ε} :=
  (Measure.mem_support_iff_forall p).mp (h.mem_support_iff.mpr hs) _ (ks_mem_nhds p hp he)

end NonparametricBayes

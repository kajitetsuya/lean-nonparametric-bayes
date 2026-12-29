/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalComparison

/-! # A uniform expected-TV theorem for a local normal approximation
GV (2017), Theorems 12.8–9, pp. 371–376. Neighborhoods, truths, scores, information, and sampling laws may all vary along a filter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

theorem exists_cost {c : ℝ} (hc : 0 < c) (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 2*t ≤ c/8 ∧ cost c L t t t t ≤ ε := by
  have h : Continuous (fun t => cost c L t t t t) := by unfold cost;fun_prop
  have ht : Tendsto (fun t => cost c L t t t t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [cost] using h.continuousWithinAt (s := Ioi 0) (x := 0)
      |>.tendsto
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ c/16 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,h₁,h₂,h₃⟩ := (hp.and
    (h₀.and (ht.eventually (ge_mem_nhds he)))).exists
  exact ⟨t,h₁,by linarith,h₃⟩

variable {J : Type*} {l : Filter J}
    {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    {θ s I : J → ℝ} {Z : ∀ j, X j → ℝ}

theorem tendsto_expected_normal (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (S : ∀ j, Kernel (X j) ℝ) [∀ j, IsMarkovKernel (S j)] (hz : ∀ j, Measurable (Z j))
    (h : ∀ ε : ℝ, 0 < ε → ∃ c L : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      (μ j).real {x | ¬ Certified (S j x) (θ j) (s j) (I j) (Z j x) c L t t t t} ≤ ε) :
    Tendsto (fun j => meanTV (μ j) (S j) (comparison (θ j) (s j) (I j) (hz j))) l (𝓝 0) := by
  refine tendsto_meanTV μ S _ ?_
  intro ε he
  obtain ⟨c,L,hc,hL⟩ := h ε he
  obtain ⟨t,ht,ht',hb⟩ := exists_cost hc L he
  filter_upwards [hL t ht] with j hj
  refine ⟨{x | Certified (S j x) (θ j) (s j) (I j) (Z j x) c L t t t t},hj,?_⟩
  intro x hx
  exact (Certified.tvDist_target_le_cost hx hc ht.le ht' ht.le ht.le).trans hb

end NonparametricBayes.LocalAsymptoticNormality

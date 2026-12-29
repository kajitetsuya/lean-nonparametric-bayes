/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.JointTransport

/-! # Outer almost sure convergence of conditional tests
GV (2017), Theorem 12.2, pp. 364–365, Control entire tails of failure events, without assuming their measurability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
open scoped Topology

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

def JointAS (μ : Measure Ω) (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (x : ∀ n, Ω → Fin n → X) (Q : ℕ → Ω → Measure (ProbabilityMeasure X))
    (f : I → X → ℝ) (b : GoalMean I) :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (r n)) ∧
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, r n ω ≤ ENNReal.ofReal ε) ∧
    ∀ n, ∀ i : Fin n, ∀ a : Bool, JointBound μ (posteriorSpace D (α.real univ) n)
      (fun z => BridgeLimit.posterior (x n z.1) i f (Q n z.1) a z.2) b (r n)

def OuterBrackets (μ : Measure Ω) (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (x : ∀ n, Ω → Fin n → X) (Q : ℕ → Ω → Measure (ProbabilityMeasure X))
    (f : I → X → ℝ) (b : GoalMean I) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N => μ {ω | ∃ n ≥ N,
    ¬ Brackets α D (x n ω) f (Q n ω) b ε}) atTop (𝓝 0)

theorem tendsto_vanishing_tails {U : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (U n))
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ U n) :
    Tendsto (fun k => μ {ω | ∃ n ≥ k, ω ∈ U n}) atTop (𝓝 0) := by
  let T := fun k => {ω | ∃ n ≥ k, ω ∈ U n}
  have ht (k) : MeasurableSet (T k) := by
    unfold T
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    by_cases h : k ≤ i
    · simpa [h] using hm i
    simp [h]
  have h₀ : μ (⋂ k, T k) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with ω hω
    obtain ⟨k,hk⟩ := eventually_atTop.mp hω
    intro h
    obtain ⟨n,hn,h'⟩ := mem_iInter.mp h k
    exact hk n hn h'
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := T) (fun k => (ht k).nullMeasurableSet)
    (fun i j hij ω ⟨n,hn,h⟩ => ⟨n,hij.trans hn,h⟩) ⟨0,measure_ne_top _ _⟩
  rwa [h₀] at h

theorem JointAS.outerBrackets_outer {x : ∀ n, Ω → Fin n → X}
    {Q : ℕ → Ω → Measure (ProbabilityMeasure X)}
    {f : I → X → ℝ} {b : GoalMean I} (h : IsDirichletProcess α D)
    (hj : JointAS μ α D x Q f b) : OuterBrackets μ α D x Q f b := by
  intro ε he
  obtain ⟨r,hm,hl,ha⟩ := hj ε he
  have hs : ∀ᵐ ω ∂μ, ∀ n, r n ω ≤ ENNReal.ofReal ε →
      Brackets α D (x n ω) f (Q n ω) b ε := by
    apply ae_all_iff.mpr
    intro n
    have hb : ∀ᵐ ω ∂μ, ∀ i : Fin n, ∀ a : Bool, r n ω ≤ ENNReal.ofReal ε →
        ∀ φ, LipschitzTest φ → Sandwich (posteriorSpace D (α.real univ) n)
          (fun u => φ (BridgeLimit.posterior (x n ω) i f (Q n ω) a u)) (b φ) ε := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => ?_
      have := isProbabilityMeasure_posteriorSpace h (Nat.zero_lt_of_lt i.isLt)
      exact (ha n i a).ae_sandwich_sections.mono fun _ hh => hh ε he
    filter_upwards [hb] with ω hw hr i φ hφ a
    exact hw i a hr φ hφ
  let U := fun n => {ω | ENNReal.ofReal ε < r n ω}
  have ht := tendsto_vanishing_tails (μ := μ) (U := U)
    (fun n => measurableSet_lt measurable_const (hm n))
    (hl.mono fun _ h' => h'.mono fun _ h'' => not_lt_of_ge h'')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun k => measure_mono_ae ?_
  filter_upwards [hs] with ω hw
  rintro ⟨n,hn,h'⟩
  exact ⟨n,hn,lt_of_not_ge fun h₁ => h' (hw n h₁)⟩

end NonparametricBayes.OuterTest

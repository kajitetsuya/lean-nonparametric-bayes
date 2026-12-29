/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ExponentialLift

/-! # A bounded-Lipschitz limit on the posterior realization space
GV (2017), Theorem 12.2. A single error tending to zero covers both
centerings and all Lipschitz tests at once. The error can be a
measurable data majorant of the conditional bootstrap distance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open scoped Topology
attribute [local instance] isProbabilityMeasure_exponentials

variable {X I : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ} {f : I → X → ℝ}

def Controls {n : ℕ} (x : Fin n → X) (f : I → X → ℝ)
    (target : ((I → ℝ) → ℝ) → ℝ) (r : ℝ) :=
  ∀ i : Fin n, ∀ φ : (I → ℝ) → ℝ, LipschitzTest φ →
    AEMeasurable (fun u => φ (bootstrap x i f u)) (exponentials n) ∧
      |(∫ u, φ (bootstrap x i f u) ∂exponentials n)-target φ| ≤ r

/-- For both centerings and every bounded Lipschitz test, the posterior mean of the test is within
`r` of its target, through integrable lower and upper bounds. -/
def Brackets {n : ℕ} (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (x : Fin n → X) (f : I → X → ℝ) (Q : Measure (ProbabilityMeasure X))
    (target : ((I → ℝ) → ℝ) → ℝ) (r : ℝ) :=
  ∀ i : Fin n, ∀ φ : (I → ℝ) → ℝ, LipschitzTest φ → ∀ a : Bool,
    Sandwich (posteriorSpace D (α.real univ) n) (fun z => φ (posterior x i f Q a z)) (target φ) r

theorem brackets_of_controls (h : IsDirichletProcess α D)
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z)
    (hf : ∀ j, Measurable (f j)) (hF : ∀ j z, |f j z| ≤ G z)
    {n : ℕ} {x : Fin n → X} {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    (hq : IsDirichletProcess (α+∑ j, Measure.dirac (x j)) Q)
    {target : ((I → ℝ) → ℝ) → ℝ} {r : ℝ} (hc : Controls x f target r) :
    Brackets α D x f Q target (r+penalty α D G x) := by
  intro i φ ht a
  exact sandwich_augment h (measurePreserving_weighted _ _) hq hg hi hp hf hF ht
    (hc i φ ht).1 (hc i φ ht).2 a

theorem eventually_brackets_posterior_transfer (h : IsDirichletProcess α D)
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z)
    (hf : ∀ j, Measurable (f j)) (hF : ∀ j z, |f j z| ≤ G z)
    {x : ∀ n, Fin n → X} {Q : ℕ → Measure (ProbabilityMeasure X)} [∀ n, IsProbabilityMeasure (Q n)]
    (hq : ∀ᶠ n in atTop, IsDirichletProcess (α+∑ j, Measure.dirac (x n j)) (Q n))
    {target : ((I → ℝ) → ℝ) → ℝ} {r : ℕ → ℝ} (hc : ∀ᶠ n in atTop, Controls (x n) f target (r n))
    (hr : Tendsto r atTop (𝓝 0))
    {b : ℝ} (he : Tendsto (fun n => empirical G (x n)) atTop (𝓝 b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Brackets α D (x n) f (Q n) target ε := by
  intro ε hε
  have ht := hr.add (tendsto_penalty (α := α) (D := D) he)
  rw [zero_add] at ht
  filter_upwards [hq,hc,ht.eventually (ge_mem_nhds hε)] with n hn h₁ h₂
  intro i φ hφ a
  exact (brackets_of_controls h hg hi hp hf hF hn h₁ i φ hφ a).mono h₂

end NonparametricBayes.BridgeLimit

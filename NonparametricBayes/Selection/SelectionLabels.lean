/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveSelection

/-! # Model-index events on a tagged parameter space
GV (2017), Theorem 10.25, (10.36)–(10.37), p. 301.
All larger labels are excluded, together with those smaller
labels separated on their entire sieve. The resulting event
is measurable for countably many measurable label fibers.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace NonparametricBayes

def excludedLabels {I Θ : Type*} (S : I → Set Θ) (d : Θ → ℝ)
    (x : I → ℝ) (H ε v : ℝ) :=
  {i | √H*ε < x i ∨ ∀ θ ∈ S i, v ≤ d θ}

theorem measurableSet_label_event {I Θ : Type*} [Countable I] [MeasurableSpace Θ]
    {tag : Θ → I} (h : ∀ i, MeasurableSet (tag ⁻¹' {i})) (B : Set I) :
    MeasurableSet (tag ⁻¹' B) := by
  rw [show tag ⁻¹' B = ⋃ i ∈ B, tag ⁻¹' {i} by ext; simp]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ => h i

theorem excludedLabels_separated_le {I Θ : Type*} {S : I → Set Θ} {tag : Θ → I}
    (ht : ∀ i, ∀ θ ∈ S i, tag θ = i)
    (d : Θ → ℝ) (x : I → ℝ) (H ε v : ℝ) :
    ∀ i, ∀ θ ∈ tag ⁻¹' excludedLabels S d x H ε v, θ ∈ S i →
      x i ≤ √H*ε → v ≤ d θ := by
  intro i θ hθ hs hx
  rw [mem_preimage,ht i θ hs] at hθ
  exact (Or.resolve_left hθ (not_lt_of_ge hx)) θ hs

theorem eventually_excludedLabels_le {I Θ : ℕ → Type*}
    {S : ∀ n, I n → Set (Θ n)} {tag : ∀ n, Θ n → I n}
    (ht : ∀ n i, ∀ θ ∈ S n i, tag n θ = i)
    (d : ∀ n, Θ n → ℝ) (x : ∀ n, I n → ℝ) (H : ℝ) {ε L : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 ≤ ε n) (hl : Tendsto L atTop atTop) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ i, ∀ θ ∈ tag n ⁻¹' excludedLabels (S n) (d n) (x n) H (ε n) (L n*ε n),
      θ ∈ S n i → x n i ≤ √H*ε n → M*√H*ε n ≤ d n θ := by
  filter_upwards [he,hl.eventually (eventually_ge_atTop (M*√H))] with n hn hln
  intro i θ hθ hs hx
  exact (mul_le_mul_of_nonneg_right hln hn).trans
    (excludedLabels_separated_le (ht n) (d n) (x n) _ _ _ i θ hθ hs hx)

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.MatchedBoxes

/-! # Approximation on routed partitions
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(i)–(v), PDF p. 21, with estimates on actual
leaf widths, an explicit mismatch mass, and a separate crossing
condition for the continuous case. No product assumption is
imposed on the design law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {X R L I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {G : Set X}
  {leaf : X → L} {f : X → ℝ} {H C t B : ℝ} {N : ℕ}

theorem exists_matched_approximation (a : R → I → ℝ) (m : R → I → ℕ)
    (parent : L → R) (coord : I → X → ℝ)
    (hH : 0 ≤ H) (hc : 1 ≤ C) (ha : ∀ r i, a r i ∈ Ioc (0:ℝ) 1)
    (hm : ∀ r, Counts (a r) N (m r)) (ht : ∀ r, t ≤ bandwidth (a r) N)
    (hmG : MeasurableSet G) (hb : 0 ≤ B) (hB : ∀ x, |f x| ≤ B)
    (hf : ∀ x ∈ G, ∀ y ∈ G, parent (leaf x) = parent (leaf y) →
      |f x-f y| ≤ H * ∑ i, |coord i x-coord i y| ^ a (parent (leaf x)) i)
    (hw : ∀ x ∈ G, ∀ y ∈ G, leaf x = leaf y → ∀ i,
      |coord i x-coord i y| ≤ C*(2:ℝ)^(-(m (parent (leaf x)) i:ℝ))) :
    let D := widthCost H C (Fintype.card I) t
    ∃ z : L → ℝ, (∀ l, |z l| ≤ B) ∧
      (μ Gᶜ = 0 → ∀ᵐ x ∂μ, |f x-z (leaf x)| ≤ D) ∧
      ∀ v : ℝ, 0 < v → (∫⁻ x, ENNReal.ofReal (|f x-z (leaf x)|^v) ∂μ) ≤
        ENNReal.ofReal (D^v) + ENNReal.ofReal ((2*B)^v)*μ Gᶜ := by
  have h := tree_oscillation a m (parent ∘ leaf) coord f (leaf := leaf)
    (fun _ _ _ _ he => congrArg parent he) hH hc ha hm ht hf hw
  obtain ⟨z,hz,he,hi⟩ := h.exists_bounded (μ := μ) hmG hb hB
  exact ⟨z,hz,fun hh => ae_zero_error_le (g := fun x => z (leaf x)) hh he,hi⟩

theorem exists_abs_sub_le_widthCost_add (a : R → I → ℝ) (m : R → I → ℕ)
    (parent : L → R) (coord : I → X → ℝ) (lo hi : R → I → ℝ)
    (profile : R → (I → ℝ) → ℝ)
    (hH : 0 ≤ H) (hc : 1 ≤ C) (ha : ∀ r i, a r i ∈ Ioc (0:ℝ) 1)
    (hm : ∀ r, Counts (a r) N (m r)) (ht : ∀ r, t ≤ bandwidth (a r) N)
    (hmG : MeasurableSet G)
    (hf : ∀ r x y, |profile r x - profile r y| ≤ H * ∑ i, |x i-y i| ^ a r i)
    (hw : ∀ x y, leaf x = leaf y → ∀ i,
      |coord i x-coord i y| ≤ C*(2:ℝ)^(-(m (parent (leaf x)) i:ℝ)))
    (hb : 0 ≤ B)
    (he : ∀ x, let r := parent (leaf x); let v := profile r (fun i => clamp (lo r i) (hi r i) (coord i x));
      (x ∈ G → f x = v) ∧ (x ∉ G → |f x-v| ≤ B)) :
    let D := widthCost H C (Fintype.card I) t
    ∃ z : L → ℝ, (∀ x, |f x-z (leaf x)| ≤ D+B) ∧
      (∀ x ∈ G, |f x-z (leaf x)| ≤ D) ∧
      ∀ v : ℝ, 0 < v → (∫⁻ x, ENNReal.ofReal (|f x-z (leaf x)|^v) ∂μ) ≤
        ENNReal.ofReal (D^v) + ENNReal.ofReal ((D+B)^v)*μ Gᶜ := by
  let r := parent ∘ leaf
  let p (i : I) (x : X) := clamp (lo (r x) i) (hi (r x) i) (coord i x)
  let g (x : X) := profile (r x) (fun i => p i x)
  have hg : Oscillation leaf univ g (widthCost H C (Fintype.card I) t) := by
    refine tree_oscillation a m r p g (fun _ _ _ _ h => congrArg parent h) hH hc ha hm ht ?_ ?_
    · intro x _ y _ h
      unfold g
      rw [← h]
      exact hf _ _ _
    intro x _ y _ h i
    have hr : r y = r x := congrArg parent h.symm
    unfold p
    rw [hr]
    exact (clamp_contraction _ _ _ _).trans (hw _ _ h i)
  exact hg.exists_projected hmG (fun x hx => (he x).1 hx) hb (fun x hx => (he x).2 hx)

end NonparametricBayes.RegressionTree

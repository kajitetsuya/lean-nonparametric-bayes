/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.FieldSimp

/-! # A single functional witnessing a convex lower bound
GV (2017), Proposition D.1, pp. 533–534. A Hahn–Banach route to attainment
that does not require a compact set of alternative laws.
-/
@[expose] public section
open Set
namespace NonparametricBayes

/-- Separation with a prescribed normalization. The convex set may be
unbounded and the positively homogeneous function need not be a norm. -/
theorem exists_uniform_separator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {S : Set E} {δ : ℝ} (hs : Convex ℝ S)
    (hc : Continuous p) (hv : ConvexOn ℝ univ p) (hn : ∀ x, 0 ≤ p x)
    (hh : ∀ a : ℝ, 0 ≤ a → ∀ x, p (a • x) = a * p x)
    (h : ∀ x ∈ S, δ ≤ p x) :
    ∃ f : StrongDual ℝ E, (∀ x, f x ≤ p x) ∧ ∀ x ∈ S, δ ≤ f x := by
  rcases le_or_gt δ 0 with hδ|hδ
  · exact ⟨0,fun x => hn x,fun _ _ => hδ⟩
  let U := {x | p x < δ}
  have ho : IsOpen U := isOpen_lt hc continuous_const
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change p x < δ at hx
    change p y < δ at hy
    change p _ < δ
    refine (hv.2 (mem_univ x) (mem_univ y) ha hb hab).trans_lt ?_
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with e|ha
    · subst a; simp_all
    linarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb,
      congrArg (fun r => r * δ) hab]
  have hd : Disjoint U S := Set.disjoint_left.mpr fun x hx hx' => (h x hx').not_gt hx
  obtain ⟨g,u,hg,hu'⟩ := geometric_hahn_banach_open hu ho hs hd
  have hz : p 0 = 0 := by simpa using hh 0 le_rfl 0
  have hp : 0 < u := by simpa using hg 0 (show p 0 < δ by rwa [hz])
  refine ⟨(δ/u) • g,?_,?_⟩
  · intro x
    simp only [smul_apply,smul_eq_mul]
    by_contra! hx
    have hx' : 0 < g x := pos_of_mul_pos_right ((hn x).trans_lt hx) (by positivity)
    have hmem : (u / g x) • x ∈ U := by
      change p _ < δ
      rw [hh _ (by positivity)]
      field_simp at hx ⊢
      linarith
    have hl := hg _ hmem
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx'.ne'] at hl
    exact lt_irrefl _ hl
  · intro x hx
    simp only [smul_apply,smul_eq_mul]
    exact (div_mul_cancel₀ δ hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hu' x hx) (by positivity))

end NonparametricBayes

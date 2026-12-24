/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.IID

/-! # Packing and strict covering bounds
GV (2017), Appendix C.1, p. 528, equation (C.1). Bounds are on finite
witnesses, so they apply to empty sets, and to sets with no finite cover.
The center space can differ from the index space.
-/
@[expose] public section
open Set
namespace NonparametricBayes
variable {Θ Y : Type*} {S : Set Θ} {d : Θ → Θ → ℝ} {e : Y → Θ → ℝ}
    {r : ℝ} {F : Finset Θ} {C : Finset Y}

/-- Centers are in the first argument. Balls are open. -/
def StrictNet (S : Set Θ) (e : Y → Θ → ℝ) (r : ℝ) (C : Finset Y) : Prop :=
  ∀ x ∈ S, ∃ y ∈ C, e y x < r

/-- Separation is non-strict, and the packing is internal. -/
def IsPacking (S : Set Θ) (d : Θ → Θ → ℝ) (r : ℝ) (F : Finset Θ) : Prop :=
  ↑F ⊆ S ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r ≤ d x y

/-- Covering by open balls with pairwise diameter strictly below the
packing radius bounds the size of every finite packing. -/
theorem StrictNet.card_packing_le {s : ℝ} (h : StrictNet S e s C) (hp : IsPacking S d r F)
    (ht : ∀ y ∈ C, ∀ x ∈ S, ∀ z ∈ S, e y x < s → e y z < s → d x z < r) :
    F.card ≤ C.card := by
  have he (x : ↥F) : ∃ y : ↥C, e y.val x.val < s := by
    obtain ⟨y,hy,hl⟩ := h x (hp.1 x.property)
    exact ⟨⟨y,hy⟩,hl⟩
  choose g hg using he
  have hi : Function.Injective g := by
    intro x z hx
    apply Subtype.ext
    by_contra hn
    have hz := ht (g z) (g z).property x (hp.1 x.property) z (hp.1 z.property)
      (hx ▸ hg x) (hg z)
    exact hz.not_ge (hp.2 x x.property z z.property hn)
  simpa using Fintype.card_le_of_injective g hi

theorem StrictNet.half_packing_le (h : StrictNet S e (r/2) C) (hp : IsPacking S d r F)
    (ht : ∀ y ∈ C, ∀ x ∈ S, ∀ z ∈ S, d x z ≤ e y x + e y z) : F.card ≤ C.card := by
  apply h.card_packing_le hp
  intro y hy x hx z hz h₁ h₂
  linarith [ht y hy x hx z hz]

/-- A bound on all finite packings yields a simultaneous maximum packing
and strict internal net. Symmetry and the diagonal condition are local. -/
theorem exists_packing_net {N : ℕ} (hd : ∀ x ∈ S, d x x < r)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x)
    (hb : ∀ F, IsPacking S d r F → F.card ≤ N) :
    ∃ F, IsPacking S d r F ∧ StrictNet S d r F ∧ F.card ≤ N ∧
      ∀ G, IsPacking S d r G → G.card ≤ F.card := by
  classical
  let A := {k : ℕ | ∃ F, IsPacking S d r F ∧ F.card = k}
  have hA : A.Nonempty := ⟨0,∅,by simp [IsPacking],rfl⟩
  have hu : BddAbove A := by
    refine ⟨N,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    exact hb F hF
  obtain ⟨F,hF,he⟩ := Nat.sSup_mem hA hu
  have hmax (G) (hg : IsPacking S d r G) : G.card ≤ F.card := by
    rw [he]
    exact le_csSup hu ⟨G,hg,rfl⟩
  refine ⟨F,hF,?_,hb F hF,hmax⟩
  intro x hx
  by_contra! h
  have hn : x ∉ F := fun hh => (hd x hx).not_ge (h x hh)
  have hi : IsPacking S d r (insert x F) := by
    constructor
    · intro y hy
      exact (Finset.mem_insert.mp hy).elim (fun he => he.symm ▸ hx) (fun hz => hF.1 hz)
    intro y hy z hz hne
    by_cases hyx : y = x
    · subst y
      have ht := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hne)
      rw [hs _ hx _ (hF.1 ht)]
      exact h _ ht
    have hy' := (Finset.mem_insert.mp hy).resolve_left hyx
    by_cases hzx : z = x
    · subst z
      exact h _ hy'
    exact hF.2 _ hy' _ ((Finset.mem_insert.mp hz).resolve_left hzx) hne
  have hh := hmax _ hi
  rw [Finset.card_insert_of_notMem hn] at hh
  omega

end NonparametricBayes

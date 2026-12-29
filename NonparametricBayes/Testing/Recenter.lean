/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Packing

/-! # Recentering on the tested shell
GV (2017), Appendix C.1, p. 528 and Theorem D.5, pp. 538–539.
The external centers need not correspond to a probability law.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {Θ Y X : Type*} [MeasurableSpace X] {A S : Set Θ} {d : Θ → Θ → ℝ}
    {e : Y → Θ → ℝ} {r : ℝ} {F : Finset Θ} {C : Finset Y}

/-- Select a point from the tested part of each occupied ball. Empty
balls are removed and coincident choices are merged. -/
theorem StrictNet.exists_recenter (h : StrictNet S e r C) (hs : A ⊆ S)
    (ht : ∀ y ∈ C, ∀ x ∈ A, ∀ z ∈ A, d x z ≤ e y x + e y z) :
    ∃ F : Finset Θ, ↑F ⊆ A ∧ StrictNet A d (r+r) F ∧ F.card ≤ C.card := by
  classical
  let D := C.filter (fun y => ∃ x ∈ A, e y x < r)
  have he (y : ↥D) : ∃ x ∈ A, e y.val x < r := (Finset.mem_filter.mp y.property).2
  choose g hg hd using he
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg y
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := h x (hs hx)
    let z : ↥D := ⟨y, Finset.mem_filter.mpr ⟨hy,x,hx,hyx⟩⟩
    exact ⟨g z, Finset.mem_image_of_mem g (Finset.mem_univ z),
      (ht y hy _ (hg z) x hx).trans_lt (add_lt_add (hd z) hyx)⟩
  · apply Finset.card_image_le.trans
    simpa using (Finset.card_filter_le C (fun y => ∃ x ∈ A, e y x < r))

/-- Strict nets also provide the existing diameter-cell interface. -/
theorem StrictNet.hasCells (h : StrictNet S e r C) {H : ℝ} (hc : (C.card : ℝ) ≤ Real.exp H)
    (ht : ∀ y ∈ C, ∀ x ∈ S, ∀ z ∈ S, d x z ≤ e y x + e y z) :
    HasCells S d (r+r) H := by
  let E := Fintype.equivFin (↥C)
  apply hasCells_of_net (fun x y => e y x) (fun j => (E.symm j).val) (by simpa using hc)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    exact ⟨E ⟨y,hy⟩, by simpa using hxy.le⟩
  · intro x hx z hz j
    exact ht _ (E.symm j).property _ hx _ hz

/-- An internal net permits tests of precisely the stated radius. -/
theorem StrictNet.testable {P : Measure X} {Q : Θ → Measure X}
    {α β : ℝ≥0∞} (h : StrictNet A d r F) (hs : ↑F ⊆ A)
    (ht : ∀ x ∈ A, Testable P Q {z | z ∈ A ∧ d x z < r} α β) :
    Testable P Q A (F.card * α) β := by
  have hc (z) (hz : z ∈ A) : ∃ i : ↥F, d i.val z < r := by
    obtain ⟨x,hx,hd⟩ := h _ hz
    exact ⟨⟨x,hx⟩,hd⟩
  have he := testable_of_cover (P := P) (Q := Q) (A := A)
    (fun i : ↥F => {z | d i.val z < r}) hc (fun _ => α) (β := β)
    (fun i => ht _ (hs i.property))
  simpa using he

end NonparametricBayes

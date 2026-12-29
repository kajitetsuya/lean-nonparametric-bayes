/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Recenter
public import NonparametricBayes.Coverage.UniformSegment

/-! # Uniform entropy control on scalar sieve shells
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A2(iii), PDF p. 9. Choose one point in each occupied bin. The centers are internal, and no completeness or convexity of the sieve is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} {r : ℝ}

def bin (r x : ℝ) := ⌊4*x/r⌋₊

theorem bin_spec (hr : 0 < r) {x : ℝ} (hx : x ∈ Icc r (2*r)) :
    bin r x < 9 ∧ (bin r x:ℝ) ≤ 4*x/r ∧ 4*x/r < (bin r x:ℝ)+1 := by
  have ht := hr.trans_le hx.1
  have hh := Nat.floor_le (show 0 ≤ 4*x/r by positivity)
  refine ⟨?_,hh,Nat.lt_floor_add_one _⟩
  have hu : (⌊4*x/r⌋₊:ℝ) ≤ 8 :=
    hh.trans ((div_le_iff₀ hr).mpr (by linarith [hx.2]))
  have : ⌊4*x/r⌋₊ ≤ 8 := by exact_mod_cast hu
  exact Nat.lt_succ_of_le this

theorem bin_distance_lt (hr : 0 < r) {x y : ℝ} (hx : x ∈ Icc r (2*r))
    (hy : y ∈ Icc r (2*r)) (he : bin r x = bin r y) : |x-y| < r/2 := by
  obtain ⟨_,h₁,h₂⟩ := bin_spec hr hx
  obtain ⟨_,h₃,h₄⟩ := bin_spec hr hy
  rw [he] at h₁ h₂
  rw [le_div_iff₀ hr] at h₁ h₃
  rw [div_lt_iff₀ hr] at h₂ h₄
  rw [abs_lt]
  constructor <;> linarith

theorem exists_internal_bins (hr : 0 < r) (g : X → ℝ) (S : Set X)
    (h : ∀ x ∈ S, g x ∈ Icc r (2*r)) :
    ∃ F : Finset X, F.card ≤ 9 ∧ (↑F : Set X) ⊆ S ∧
      StrictNet S (fun x y => |g x-g y|) (r/2) F := by
  classical
  let B := (Finset.range 9).filter fun j => ∃ x ∈ S, bin r (g x) = j
  have he (i : ↥B) : ∃ x ∈ S, bin r (g x) = i.val := (Finset.mem_filter.mp i.property).2
  choose f hf hb using he
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ,Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range 9)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hf i
  intro x hx
  let i : ↥B := ⟨bin r (g x),Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (bin_spec hr (h x hx)).1,x,hx,rfl⟩⟩
  exact ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _),
    bin_distance_lt hr (h _ (hf i)) (h _ hx) (hb i)⟩

end NonparametricBayes.SieveCoverage

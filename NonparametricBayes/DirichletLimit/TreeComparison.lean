/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TreeChord

/-! # Two child comparisons imply the parent comparison
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The same deterministic certificate works for every incoming mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n : ℕ}

theorem controlled_joinMass (hn : 0 < n) {p q : Fin n → ℝ} (hp : ∑ i, p i = 1)
    {g h : Rank n → ℝ} {E F : ℝ} {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0:ℝ) 1)
    (hl : Controlled p g E) (hr : Controlled q h F) :
    Controlled (joinMass ((p,q),z.1)) (joinedBridge g h z) (joinedCost n E F z) := by
  refine ⟨joinedBridge_eq_zero z hl.1 hr.1,fun k => ?_⟩
  have hL : 0 < ((n+n:ℕ):ℝ) := by positivity
  have h₂ : ((n+n:ℕ):ℝ)/2 = n := by push_cast; ring
  have hs : √((n+n:ℕ):ℝ) = √(2*(n:ℝ)) := by rw [Nat.cast_add,two_mul]
  rcases le_total k.val n with hk|hk
  · have h₁ : (leftRank k).val = k.val := min_eq_left hk
    have h₀ : (rightRank k).val = 0 := Nat.sub_eq_zero_of_le hk
    have hc := Chord.left (t := fraction (leftRank k)) (p := massTo p (leftRank k).val)
      (g := g (leftRank k)) (E := max E F) hL hz (add_le_energy n z) (energy_radius_le n z)
      (by rw [h₂];exact (hl.2 _).mono (le_max_left _ _))
    have hf : fraction k = fraction (leftRank k)/2 := by
      unfold fraction
      rw [h₁,Nat.cast_add,← two_mul (n:ℝ)]
      field_simp
    rw [massTo_left_eq p q z.1 hk,hf,joinedBridge,hr.1 _ (.inl h₀),add_zero,tent_eq_val hn k hk]
    rw [h₁,hs] at hc
    unfold normal splitSign
    rw [show (k.val:ℝ)/n*(√(2*(n:ℝ))/2)*((2*z.1-1)*radius z.2) =
        fraction (leftRank k)*(√(2*(n:ℝ))*((2*z.1-1)*radius z.2)/2) by
      unfold fraction;rw [h₁];ring]
    exact hc
  have h₁ : (leftRank k).val = n := min_eq_right hk
  have h₀ : k.val = n+(rightRank k).val := (Nat.add_sub_of_le hk).symm
  have hc := Chord.right (t := fraction (rightRank k)) (p := massTo q (rightRank k).val)
    (g := h (rightRank k)) (E := max E F) hL hz (add_le_energy n z) (energy_radius_le n z)
    (by rw [h₂];exact (hr.2 _).mono (le_max_right _ _))
  have hf : fraction k = (1+fraction (rightRank k))/2 := by
    unfold fraction
    rw [h₀,Nat.cast_add,Nat.cast_add]
    field_simp
    ring
  rw [h₀,massTo_eq_add_one hp,hf,joinedBridge,hl.1 _ (.inr h₁),zero_add,tent_eq hn k hk]
  rw [hs] at hc
  unfold normal splitSign
  rw [show (1-((rightRank k).val:ℝ)/n)*(√(2*(n:ℝ))/2)*((2*z.1-1)*radius z.2) =
      (1-fraction (rightRank k))*(√(2*(n:ℝ))*((2*z.1-1)*radius z.2)/2) by
    unfold fraction; ring]
  exact hc

end NonparametricBayes.KieferCoupling

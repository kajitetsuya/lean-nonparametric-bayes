/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SplitEnergy
public import NonparametricBayes.DirichletLimit.ChordRescale
public import NonparametricBayes.DirichletLimit.PrefixLaw
public import NonparametricBayes.DirichletLimit.GridProjection

/-! # Recursive comparison at every integer rank
Ray and van der Vaart, EJS 15 (2021), Theorem 2, p. 2228. The maximum path energy is updated once at the parent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n : ℕ}

def Controlled (p : Fin n → ℝ) (g : Rank n → ℝ) (E : ℝ) : Prop :=
  (∀ k : Rank n, k.val = 0 ∨ k.val = n → g k = 0) ∧
  ∀ k : Rank n, Chord n E (massTo p k.val) (fraction k) (g k)

def joinedBridge (g h : Rank n → ℝ) (z : ℝ × ℝ) (k : Rank (n+n)) :=
  g (leftRank k) + h (rightRank k) + tent k * normal z

def joinedCost (n : ℕ) (E F : ℝ) (z : ℝ × ℝ) := energy n z + max E F

theorem root_shift_le (a : ℝ≥0) :
    (√(2*(a:ℝ))-radius (half+a : ℝ≥0))^2 ≤ 1 := by
  have he : radius (half+a : ℝ≥0) = √(1+2*(a:ℝ)) := by
    unfold radius
    rw [NNReal.coe_add]
    change √(2*((1:ℝ)/2+a)) = _
    congr 1
    ring
  rw [he]
  have h₁ : 0 ≤ 2*(a:ℝ) := by positivity
  have hm := sqrt_le_sqrt (by linarith : 2*(a:ℝ) ≤ 1+2*a)
  nlinarith [sq_sqrt h₁,sq_sqrt (show 0 ≤ 1+2*(a:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hm (sqrt_nonneg (2*(a:ℝ)))]

theorem energy_radius_le (n : ℕ) (z : ℝ × ℝ) :
    (√((n+n:ℕ):ℝ)-radius z.2)^2 ≤ 2*energy n z := by
  have hx : ((n+n:ℕ):ℝ) = 2*((n:ℝ≥0):ℝ) := by push_cast;ring
  rw [hx]
  have h := root_shift_le n
  unfold energy
  nlinarith [sq_nonneg (√(2*((n:ℝ≥0):ℝ))+radius z.2-2*radius (half+n : ℝ≥0)),
    mul_nonneg (show 0 ≤ 2*((n:ℝ≥0):ℝ) by positivity) (sq_nonneg (splitSign z.1))]

theorem add_le_energy (n : ℕ) (z : ℝ × ℝ) :
    ((n+n:ℕ):ℝ)*(2*z.1-1)^2 ≤ energy n z := by
  unfold energy splitSign
  rw [Nat.cast_add,NNReal.coe_natCast,← two_mul]
  exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (sq_nonneg _))

theorem joinedBridge_eq_zero {g h : Rank n → ℝ} (z : ℝ × ℝ)
    (hg : ∀ k : Rank n, k.val = 0 ∨ k.val = n → g k = 0)
    (hh : ∀ k : Rank n, k.val = 0 ∨ k.val = n → h k = 0)
    (k : Rank (n+n)) (hk : k.val = 0 ∨ k.val = n+n) : joinedBridge g h z k = 0 := by
  have hu : (leftRank k).val = (rightRank k).val := by simp only [leftRank,rightRank];omega
  have ht : (rightRank k).val = 0 ∨ (rightRank k).val = n := by simp only [rightRank];omega
  rw [joinedBridge,hg _ (by rw [hu];exact ht),hh _ ht,tent,hu]
  simp

end NonparametricBayes.KieferCoupling

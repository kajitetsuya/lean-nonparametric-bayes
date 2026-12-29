/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoefficientCells
public import Mathlib.Data.Fintype.BigOperators

/-! # Joint entropy of finite series and nuisance parameters
GV (2017), Lemma 10.20 and Theorem 10.21, pp. 290–292.
The representation of a function or parameter need not be
unique. No measurability of the covering cells is imposed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Finset
namespace NonparametricBayes

variable {Θ Z : Type*}

def seriesSieve (f : ∀ j : ℕ, (Fin j → ℝ) → Z → Θ) (J : ℕ) (M : ℝ) (T : Set Z) :=
  {θ | ∃ (j : ℕ) (_ : j ≤ J) (x : Fin j → ℝ) (z : Z),
    (∀ i, |x i| ≤ M) ∧ z ∈ T ∧ f j x z = θ}

abbrev SeriesBins (J N L : ℕ) := Σ j : Fin (J+1), (Fin j.val → Fin N) × Fin L

theorem card_seriesBins_le (J N L : ℕ) (hN : 1 ≤ N) :
    Fintype.card (SeriesBins J N L) ≤ (J+1)*N^J*L := by
  unfold SeriesBins
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : Fin (J+1), N^J*L := by
      refine sum_le_sum fun j _ => ?_
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (Nat.le_of_lt_succ j.isLt))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem hasCells_seriesSieve {f : ∀ j : ℕ, (Fin j → ℝ) → Z → Θ}
    {J : ℕ} {M δ ρ D r v h : ℝ} {T : Set Z} {e : Z → Z → ℝ} {d : Θ → Θ → ℝ}
    (hd : 0 < δ) (hn : HasCells T e ρ h)
    (hc : (J+1:ℝ)*(binCount M δ:ℝ)^J*exp h ≤ exp v)
    (hstat : ∀ j ≤ J, ∀ x y : Fin j → ℝ, ∀ z ∈ T, ∀ u ∈ T,
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      √(squareError x y) ≤ D → e z u ≤ ρ → d (f j x z) (f j y u) ≤ r)
    (hD : √(J:ℝ)*δ ≤ D) :
    HasCells (seriesSieve f J M T) d r v := by
  obtain ⟨L,V,hL,hcover,hdiam⟩ := hn
  let N := binCount M δ
  let U := fun p : SeriesBins J N L =>
    {θ | ∃ (x : Fin p.1.val → ℝ) (z : Z), x ∈ coefficientCell M δ p.2.1 ∧
      z ∈ T ∩ V p.2.2 ∧ f p.1.val x z = θ}
  apply hasCells_cells_of_finite_index U
  · have hi := Nat.cast_le (α := ℝ) |>.mpr (card_seriesBins_le J N L (by unfold N binCount;omega))
    push_cast at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans hc)
  · rintro θ ⟨j,hj,x,z,hx,hz,rfl⟩
    obtain ⟨s,hs⟩ := exists_mem_coefficientCell hd hx
    obtain ⟨i,hi⟩ := hcover z hz
    exact ⟨⟨⟨j,Nat.lt_succ_of_le hj⟩,s,i⟩,x,z,hs,⟨hz,hi⟩,rfl⟩
  rintro p θ ⟨x,z,hx,hz,rfl⟩ η ⟨y,u,hy,hu,rfl⟩
  have hj := Nat.le_of_lt_succ p.1.isLt
  refine hstat _ hj x y z hz.1 u hu.1 (fun i => (hx i).1) (fun i => (hy i).1)
    ((sqrt_squareError_le_sqrt_mul hd hx hy).trans ?_) (hdiam _ _ hz _ hu)
  exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr hj)) hd.le).trans hD

end NonparametricBayes

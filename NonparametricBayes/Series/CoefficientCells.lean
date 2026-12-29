/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesGrid
public import NonparametricBayes.Testing.IID
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Finite-dimensional grids, including dimension zero
GV (2017), Lemma 10.20, pp. 290–291. Bin the coordinates in
a translated cube. Points sharing all bins have Euclidean
distance at most the bin width times the square root of the
dimension. The bins can be restricted to any parameter subset.
-/
@[expose] public section
noncomputable section
open Real Set Finset
namespace NonparametricBayes

def binCount (M δ : ℝ) := ⌊2*M/δ⌋₊+1

def coordBin (M δ x : ℝ) := ⌊(x+M)/δ⌋₊

theorem coordBin_lt {M δ x : ℝ} (hd : 0 < δ) (hx : |x| ≤ M) :
    coordBin M δ x < binCount M δ := by
  apply Nat.lt_succ_of_le
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hd.le)

theorem coordBin_mul_le_add_and_add_lt_coordBin {M δ x : ℝ} (hd : 0 < δ) (hx : |x| ≤ M) :
    (coordBin M δ x:ℝ)*δ ≤ x+M ∧ x+M < ((coordBin M δ x:ℝ)+1)*δ := by
  have h₀ : 0 ≤ x+M := by linarith [(abs_le.mp hx).1]
  exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg h₀ hd.le)),
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩

theorem binCount_le {M δ : ℝ} (hm : 0 ≤ M) (hd : 0 < δ) :
    (binCount M δ:ℝ) ≤ 2*M/δ+1 := by
  rw [binCount,Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

def coefficientCell {j : ℕ} (M δ : ℝ) (s : Fin j → Fin (binCount M δ)) :=
  {x : Fin j → ℝ | ∀ i, |x i| ≤ M ∧ coordBin M δ (x i) = (s i).val}

theorem exists_mem_coefficientCell {j : ℕ} {M δ : ℝ} (hd : 0 < δ)
    {x : Fin j → ℝ} (hx : ∀ i, |x i| ≤ M) :
    ∃ s, x ∈ coefficientCell M δ s :=
  ⟨fun i => ⟨_,coordBin_lt hd (hx i)⟩,fun i => ⟨hx i,rfl⟩⟩

theorem sqrt_squareError_le_sqrt_mul {j : ℕ} {M δ : ℝ} (hd : 0 < δ)
    {s : Fin j → Fin (binCount M δ)} {x y : Fin j → ℝ}
    (hx : x ∈ coefficientCell M δ s) (hy : y ∈ coefficientCell M δ s) :
    √(squareError x y) ≤ √(j:ℝ)*δ := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  calc
    squareError x y ≤ ∑ _i : Fin j, δ^2 := by
      refine sum_le_sum fun i _ => ?_
      have ha := coordBin_mul_le_add_and_add_lt_coordBin hd (hx i).1
      have hb := coordBin_mul_le_add_and_add_lt_coordBin hd (hy i).1
      rw [(hx i).2] at ha
      rw [(hy i).2] at hb
      have he : |x i-y i| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem hasCells_cells_of_finite_index {Θ J : Type*} [Fintype J] {S : Set Θ} {d : Θ → Θ → ℝ}
    {r v : ℝ} (U : J → Set Θ) (hn : (Fintype.card J:ℝ) ≤ exp v)
    (hc : ∀ θ ∈ S, ∃ j, θ ∈ U j)
    (hd : ∀ j, ∀ θ ∈ U j, ∀ η ∈ U j, d θ η ≤ r) :
    HasCells S d r v := by
  let e := Fintype.equivFin J
  refine ⟨_,fun i => U (e.symm i),hn,?_,fun i θ hθ η hη => hd _ θ hθ.2 η hη.2⟩
  intro θ hθ
  obtain ⟨j,hj⟩ := hc θ hθ
  exact ⟨e j,by simpa only [e.symm_apply_apply] using hj⟩

end NonparametricBayes

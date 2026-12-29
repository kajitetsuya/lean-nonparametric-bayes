/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ScaleEntropy

/-! # Nuisance entropy from a diameter bound
GV (2017), (10.30), p. 291. Translation into a cube only
uses the diameter of the nuisance set. A drifting location
is allowed. The construction includes dimension zero.
-/
@[expose] public section
noncomputable section
open Real Set Finset
namespace NonparametricBayes

def euclideanGap {q : ℕ} (x y : Fin q → ℝ) := √(squareError x y)

theorem abs_sub_le_euclideanGap {q : ℕ} (x y : Fin q → ℝ) (i : Fin q) :
    |x i-y i| ≤ euclideanGap x y := by
  rw [euclideanGap,← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (single_le_sum (f := fun k => (x k-y k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem exists_translated_cube_le {q : ℕ} {T : Set (Fin q → ℝ)} {M : ℝ}
    (h : ∀ x ∈ T, ∀ y ∈ T, euclideanGap x y ≤ M) :
    ∃ z : Fin q → ℝ, ∀ x ∈ T, ∀ i, |x i-z i| ≤ M := by
  by_cases he : T.Nonempty
  · obtain ⟨z,hz⟩ := he
    exact ⟨z,fun x hx i => (abs_sub_le_euclideanGap x z i).trans (h x hx z hz)⟩
  exact ⟨fun _ => 0,fun x hx => (he ⟨x,hx⟩).elim⟩

theorem hasCells_translated {q : ℕ} {T : Set (Fin q → ℝ)} {M δ w h : ℝ}
    (ht : ∀ x ∈ T, ∀ y ∈ T, euclideanGap x y ≤ M)
    (hd : 0 < δ) (hw : √(q:ℝ)*δ ≤ w)
    (hn : (binCount M δ:ℝ)^q ≤ exp h) :
    HasCells T euclideanGap w h := by
  obtain ⟨z,hz⟩ := exists_translated_cube_le ht
  let U := fun s : Fin q → Fin (binCount M δ) =>
    {x : Fin q → ℝ | (x-z) ∈ coefficientCell M δ s}
  apply hasCells_cells_of_finite_index U
  · simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hn
  · intro x hx
    exact exists_mem_coefficientCell hd (x := x-z) (hz x hx)
  intro s x hx y hy
  have he : squareError (x-z) (y-z) = squareError x y := by
    simp only [squareError,Pi.sub_apply,sub_sub_sub_cancel_right]
  exact (show euclideanGap x y ≤ √(q:ℝ)*δ by
    rw [euclideanGap,← he]
    exact sqrt_squareError_le_sqrt_mul hd hx hy).trans hw

def nuisanceCost (q : ℕ) (v p U : ℝ) :=
  q*(log (3*(√(q:ℝ)+1))+v+p*log U)

theorem hasCells_nuisance {q : ℕ} {T : Set (Fin q → ℝ)} {v p U : ℝ}
    (hv : 0 ≤ v) (hp : 0 ≤ p) (hu : 1 ≤ U)
    (ht : ∀ x ∈ T, ∀ y ∈ T, euclideanGap x y ≤ exp v) :
    HasCells T euclideanGap (U^(-p)) (nuisanceCost q v p U) := by
  let A := √(q:ℝ)+1
  have hA : 1 ≤ A := le_add_of_nonneg_left (sqrt_nonneg _)
  have ha := zero_lt_one.trans_le hA
  have hu' := zero_lt_one.trans_le hu
  let δ := U^(-p)/A
  have hd : 0 < δ := by unfold δ;positivity
  have hh : √(q:ℝ)*δ ≤ U^(-p) := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ ha]
    unfold A
    linarith [show 0 < U^(-p) by positivity]
  refine hasCells_translated ht hd hh ?_
  have he : exp (log (3*A)+v+p*log U) = 3*A*exp v*U^p := by
    rw [exp_add,exp_add,exp_log (by positivity),rpow_def_of_pos hu',mul_comm p]
  have hk := one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hv)
    (one_le_mul_of_one_le_of_one_le hA (one_le_rpow hu hp))
  have hi : (binCount (exp v) δ:ℝ) ≤ exp (log (3*A)+v+p*log U) := by
    refine (binCount_le (exp_pos _).le hd).trans ?_
    rw [he]
    unfold δ
    rw [rpow_neg hu'.le]
    have hx : 2*exp v/((U^p)⁻¹/A) = 2*exp v*A*U^p := by
      field_simp
    rw [hx]
    linarith
  rw [nuisanceCost,exp_natCast_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hi q

end NonparametricBayes

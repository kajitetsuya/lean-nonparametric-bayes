/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Taylor error from oscillation on a line segment
GV (2017), Lemma 9.10, pp. 242–243. The estimate uses
derivatives only through the indicated order. No next
derivative is required, including at integer smoothness.
-/
@[expose] public section
noncomputable section
open Set
namespace NonparametricBayes

def linePolynomial (m : ℕ) (d : ℕ → ℝ → ℝ) (t : ℝ) :=
  ∑ j : Fin (m+1), d j.val 0/(j.val.factorial:ℝ)*t^j.val

theorem linePolynomial_at_zero (m : ℕ) (d : ℕ → ℝ → ℝ) :
    linePolynomial m d 0 = d 0 0 := by
  simp [linePolynomial,Fin.sum_univ_succ]

theorem hasDerivAt_linePolynomial (m : ℕ) (d : ℕ → ℝ → ℝ) (t : ℝ) :
    HasDerivAt (linePolynomial (m+1) d)
      (linePolynomial m (fun j => d (j+1)) t) t := by
  have he : linePolynomial (m+1) d = fun y => d 0 0 +
      ∑ j : Fin (m+1), d (j.val+1) 0/((j.val+1).factorial:ℝ)*y^(j.val+1) := by
    funext y
    rw [linePolynomial,Fin.sum_univ_succ]
    simp
  rw [he,linePolynomial]
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum (A := fun (j : Fin (m+1)) y =>
    d (j.val+1) 0/((j.val+1).factorial:ℝ)*y^(j.val+1)) ?_)
  intro j _
  have hh := ((hasDerivAt_id' t).fun_pow (j.val+1)).const_mul
    (d (j.val+1) 0/((j.val+1).factorial:ℝ))
  refine hh.congr_deriv ?_
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel,mul_one]
  have hp : (0:ℝ) < (j.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

theorem abs_sub_linePolynomial_le_abs_pow (m : ℕ) {d : ℕ → ℝ → ℝ} {B t : ℝ}
    (hd : ∀ j < m, ∀ y, HasDerivAt (d j) (d (j+1) y) y)
    (hb : 0 ≤ B) (h : ∀ y ∈ uIcc (0:ℝ) t, |d m y-d m 0| ≤ B) :
    |d 0 t-linePolynomial m d t| ≤ B*|t|^m := by
  induction m generalizing d t with
  | zero => simpa [linePolynomial] using h t right_mem_uIcc
  | succ m ih =>
    let f := d 0-linePolynomial (m+1) d
    let g := d 1-linePolynomial m (fun j => d (j+1))
    have hf (y : ℝ) (_ : y ∈ uIcc (0:ℝ) t) : HasDerivWithinAt f (g y) (uIcc 0 t) y :=
      ((hd 0 (by omega) y).sub (hasDerivAt_linePolynomial m d y)).hasDerivWithinAt
    have hg (y : ℝ) (hy : y ∈ uIcc (0:ℝ) t) : ‖g y‖ ≤ B*|t|^m := by
      rw [Real.norm_eq_abs]
      have ht : |y| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hy
      have hh := ih (t := y) (d := fun j => d (j+1))
        (fun j hj => hd (j+1) (by omega)) (fun z hz => h z (uIcc_subset_uIcc_left hy hz))
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hb)
    have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hf hg
      left_mem_uIcc right_mem_uIcc
    have h₀ : f 0 = 0 := by simp [f,linePolynomial_at_zero]
    rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← pow_succ] at he
    exact he

end NonparametricBayes

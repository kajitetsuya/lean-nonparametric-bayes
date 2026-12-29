/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CellKnots
public import NonparametricBayes.Series.PowerReproduction

/-! # Local polynomial coefficients independent of mesh size
GV (2017), §E.2, pp. 550–553. The same finite coefficient table
works on every cell, including cells next to repeated knots.
-/
@[expose] public section
open Set
open scoped ContDiff
namespace NonparametricBayes

theorem exists_local_power_table_eq (r : ℕ) :
    ∃ w : Fin (r+1) → (Fin r → Fin (2*r+1)) → ℝ,
      ∀ k : Fin (r+1), ∀ {K : ℕ} (m : Fin K), ∀ y ∈ Ico (0:ℝ) 1,
        (∑ i, w k (knotPattern m i)*cellSpline r m i y) = y^k.val := by
  have h (k : Fin (r+1)) := exists_shift_extraction (Nat.le_of_lt_succ k.isLt)
  choose E _ he using h
  refine ⟨fun k a => (-1:ℝ)^k.val*E k (patternPower a) 0,?_⟩
  intro k K m y hy
  have hs (l j : ℕ) : ContDiff ℝ ∞ (fun t => knotProduct K l (m.val+t) j) := by
    induction l with
    | zero => simpa [knotProduct] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)))
    | succ l ih =>
      simp_rw [knotProduct_left_eq]
      exact ih.mul ((contDiff_const.add contDiff_id).sub contDiff_const)
  have hw (i : Fin (r+1)) : ContDiff ℝ ∞ (patternPower (knotPattern m i)) := by
    rw [show patternPower (knotPattern m i) =
      (fun t => knotProduct K r (m.val+t) (activeIndex m i).val) from funext
        (patternPower_eq_knotProduct m i)]
    exact hs _ _
  have hp (t : ℝ) : (∑ i, patternPower (knotPattern m i) t*cellSpline r m i y) = (t-y)^r := by
    simp_rw [patternPower_eq_knotProduct]
    exact cellSpline_power_eq r m hy t
  have ht := he k _ _ y hw hp 0
  simp only [mul_assoc,← Finset.mul_sum]
  rw [ht,zero_sub,← mul_pow,neg_mul_neg,one_mul]

end NonparametricBayes

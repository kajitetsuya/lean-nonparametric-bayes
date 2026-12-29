/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Summable error allocation across all tree depths
Castillo (2017), Theorem 1, p. 2078 and the cutoff (15), p. 2083.
Below the cutoff the expected visit count pays for concentration.
Above it the prior concentration pays for the same probability bound.
-/
@[expose] public section
noncomputable section
open Finset
namespace NonparametricBayes

def depthWidth (b : ℝ) (m l : ℕ) : ℝ :=
  if l < m then b^m*(3/4:ℝ)^(m-l) else b^l

variable {b c p a : ℝ} {m l n : ℕ}

theorem depthWidth_pos (hb : 0 < b) (m l : ℕ) : 0 < depthWidth b m l := by
  unfold depthWidth
  split <;> positivity

theorem depthWidth_le (hb : 0 < b) (hu : b ≤ 1) (m l : ℕ) :
    depthWidth b m l ≤ b^m ∧ depthWidth b m l ≤ b^l := by
  unfold depthWidth
  split
  · rename_i h
    have ht : b^m*(3/4:ℝ)^(m-l) ≤ b^m :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    exact ⟨ht,ht.trans (pow_le_pow_of_le_one hb.le hu h.le)⟩
  · rename_i h
    exact ⟨pow_le_pow_of_le_one hb.le hu (le_of_not_gt h),le_rfl⟩

theorem depthWidth_sum_le (hb : 0 < b) (hu : b < 1) (m N : ℕ) :
    ∑ l ∈ range N, depthWidth b m l ≤ b^m*(4+(1-b)⁻¹) := by
  have hs {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) (k : ℕ) :
      ∑ i ∈ range k, x^i ≤ (1-x)⁻¹ := by
    have ht := hasSum_geometric_of_lt_one hx hy
    exact (ht.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hx _)).trans_eq ht.tsum_eq
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show N ≤ m+N by omega))
    (fun i _ _ => (depthWidth_pos hb m i).le)).trans ?_
  rw [sum_range_add,mul_add]
  apply add_le_add
  · have ht : ∑ i ∈ range m, (3/4:ℝ)^(m-1-i) ≤ 4 := by
      rw [sum_range_reflect (fun i => (3/4:ℝ)^i)]
      exact (hs (by norm_num) (by norm_num : (3/4:ℝ) < 1) m).trans_eq (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ b^m))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [depthWidth,ite_eq_left (mem_range.mp hi)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  · simp only [depthWidth,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m _)),pow_add,
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs hb.le hu N) (by positivity)

theorem le_depthWidth_information (hb : 0 < b) (hc : 0 < c) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hl : c ≤ p*2^l) (hs : c*(l+1:ℝ) ≤ a*(b^l)^2)
    (hm : (m+1:ℝ)*2^m ≤ n*(b^m)^2) :
    c*(l+1:ℝ) ≤ (a+n*p)*(depthWidth b m l)^2 := by
  rw [depthWidth]
  split
  · rename_i h
    have he : (l+1:ℝ)*2^l ≤ n*(b^m)^2*((3/4:ℝ)^(m-l))^2 := by
      have hu : (1:ℝ) ≤ (2*(3/4:ℝ)^2)^(m-l) := one_le_pow₀ (by norm_num)
      calc
        _ ≤ (m+1:ℝ)*2^l*1 := by rw [mul_one];gcongr
        _ ≤ (m+1:ℝ)*2^l*(2*(3/4:ℝ)^2)^(m-l) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (m+1:ℝ)*2^m*((3/4:ℝ)^(m-l))^2 := by
          rw [mul_pow,← pow_mul, mul_comm 2 (m-l),pow_mul,← mul_assoc,
            mul_assoc ((m:ℝ)+1),← pow_add,Nat.add_sub_of_le h.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^l)
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left he hc.le,
      mul_le_mul_of_nonneg_right hl (by positivity :
        0 ≤ (n:ℝ)*(b^m)^2*((3/4:ℝ)^(m-l))^2),
      show 0 ≤ a*(b^m)^2*((3/4:ℝ)^(m-l))^2*2^l by positivity]
  exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))

end NonparametricBayes

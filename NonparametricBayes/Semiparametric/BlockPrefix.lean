/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BlockSignal

/-! # Regrouping variance defects on finite prefixes
GV (2017), Theorem 12.17(iv), pp. 386–387. An arbitrary finite exceptional prefix is retained explicitly.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open Finset

theorem split_blocks_eq (f : ℕ → ℝ) (k N : ℕ) :
    ∑ j ∈ range (k*N), f j = ∑ i ∈ range N, ∑ s ∈ range k, f (k*i+s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem prefix_charge_le {f g : ℕ → ℝ} {k : ℕ} (hk : 0 < k) (M N : ℕ)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i ≥ M, ∀ s ∈ range k, k*f (k*i+s) ≤ g i) :
    ∑ j ∈ range N, f j ≤ (∑ j ∈ range (k*M), f j) + ∑ i ∈ range N, g i := by
  let F := fun i => ∑ s ∈ range k, f (k*i+s)
  have he (i) (hi : M ≤ i) : F i ≤ g i := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
    have hh := Finset.sum_le_sum (h i hi)
    rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
    exact hh
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_mul_of_pos_left N hk))
    (fun j _ _ => hf j)).trans ?_
  rw [split_blocks_eq,split_blocks_eq]
  by_cases hN : N ≤ M
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono hN)
      (fun _ _ _ => sum_nonneg fun j _ => hf _)).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ => hg i))
  have hm := le_of_not_ge hN
  rw [← sum_range_add_sum_Ico _ hm]
  apply add_le_add_right
  refine (sum_le_sum (fun i hi => he i (mem_Ico.mp hi).1)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => hg i)

def charge (r : ℝ) (c : ℕ → ℝ) (n i : ℕ) := c i^2*defect (signal r 1 n i)
def weight (r : ℝ) (c : ℕ → ℝ) (k n i : ℕ) := c i^2*fit (signal r k n i)

theorem charge_nonneg (r : ℝ) (c : ℕ → ℝ) (n i : ℕ) : 0 ≤ charge r c n i :=
  mul_nonneg (sq_nonneg _) (defect_nonneg (signal_nonneg _ _ _ _))

theorem weight_nonneg (r : ℝ) (c : ℕ → ℝ) (k n i : ℕ) : 0 ≤ weight r c k n i := by
  have hx := signal_nonneg r k n i
  unfold weight fit
  positivity

theorem weight_step_le {r : ℝ} {b : ℕ} (hb : 2 ≤ (b:ℝ)^(2*r)) (c : ℕ → ℝ) (k n i : ℕ) :
    weight r c (k*b) n i ≤ weight r c k n i :=
  mul_le_mul_of_nonneg_left (fit_mono (signal_nonneg _ _ _ _)
    (by linarith [two_mul_signal_le_signal hb k n i,signal_nonneg r (k*b) n i])) (sq_nonneg _)

end NonparametricBayes.WhiteNoise

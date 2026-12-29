/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BlockPrefix

/-! # Iteration across separated precisions
GV (2017), Theorem 12.17(iv), pp. 386–387. The same discrepancy is bounded at every fixed dilation. Adding these bounds telescopes before any sample-size limit is taken.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open Finset
open scoped Topology

variable {r C : ℝ} {b : ℕ} {c : ℕ → ℝ}

def overhead (r C : ℝ) := C*(2*2^(2*r))

theorem exists_one_step_le (hr : 0 < r) (hb : 2 ≤ (b:ℝ)^(2*r)) (hC : 0 < C)
    (hc : compressed c C) {k : ℕ} (hk : 0 < k) :
    ∃ J : ℕ, ∀ n N : ℕ,
    ∑ i ∈ range N, charge r c n i ≤ (∑ i ∈ range J, charge r c n i) +
      overhead r C*((∑ i ∈ range N, weight r c k n i) -
        (∑ i ∈ range N, weight r c (k*b) n i)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hc k hk).and (eventually_gt_atTop 0))
  refine ⟨k*M,fun n N => ?_⟩
  rw [← sum_sub_distrib,mul_sum]
  refine prefix_charge_le hk M N (charge_nonneg r c n)
    (fun i => mul_nonneg (by unfold overhead;positivity)
      (sub_nonneg.mpr (weight_step_le hb c k n i))) ?_
  intro i hi s hs
  obtain ⟨h₁,h₂⟩ := hM i hi
  have h₃ := block_charge_le hr hb hk h₂ (mem_range.mp hs) n
  unfold charge weight overhead
  rw [← mul_assoc]
  refine (mul_le_mul (h₁ s hs) h₃ (defect_nonneg (signal_nonneg _ _ _ _))
    (by positivity)).trans_eq ?_
  ring

theorem exists_many_steps_le (hr : 0 < r) (hb : 2 ≤ (b:ℝ)^(2*r)) (hp : 0 < b) (hC : 0 < C)
    (hc : compressed c C) (L : ℕ) :
    ∃ J : ℕ, ∀ n N : ℕ, L*(∑ i ∈ range N, charge r c n i) ≤
      L*(∑ i ∈ range J, charge r c n i) + overhead r C*((∑ i ∈ range N, weight r c 1 n i) -
        (∑ i ∈ range N, weight r c (b^L) n i)) := by
  induction L with
  | zero => exact ⟨0,by simp⟩
  | succ L ih =>
    obtain ⟨J,hJ⟩ := ih
    obtain ⟨K,hK⟩ := exists_one_step_le hr hb hC hc (show 0 < b^L by positivity)
    refine ⟨max J K,fun n N => ?_⟩
    have h (j) (hj : j ≤ max J K) : ∑ i ∈ range j, charge r c n i ≤
        ∑ i ∈ range (max J K), charge r c n i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => charge_nonneg _ _ _ _)
    rw [Nat.cast_succ,pow_succ]
    linarith only [hJ n N,hK n N,h K (le_max_right _ _),
      mul_le_mul_of_nonneg_left (h J (le_max_left _ _)) (Nat.cast_nonneg (α := ℝ) L)]

end NonparametricBayes.WhiteNoise

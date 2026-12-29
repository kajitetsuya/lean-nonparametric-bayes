/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A common summable-event budget for the strong approximation
GV (2017), Theorem 12.5, pp. 366–367, Outer probabilities suffice even when an event is not known measurable.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_eventually_notMem_of_rare_outside {A : ℕ → Set Ω} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, P (A n) ≤ ENNReal.ofReal (C*((n:ℝ)^2)⁻¹)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let B := fun n => if N ≤ n then A n else ∅
  have hs : Summable (fun n : ℕ => C*((n:ℝ)^2)⁻¹) :=
    (summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left C
  have hh : (∑' n, P (B n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_lt_top.ne (tsum_le_tsum fun n => ?_)
    unfold B
    split
    · exact hN _ ‹_›
    simp
  filter_upwards [ae_eventually_notMem hh] with ω hω
  filter_upwards [hω,eventually_ge_atTop N] with n hn h
  simpa [B,h] using hn

theorem exp_log_neg_two {n : ℕ} (hn : 0 < n) :
    exp (-2*log n) = ((n:ℝ)^2)⁻¹ := by
  rw [neg_mul,exp_neg,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_natCast_mul,
    exp_log (by positivity)]

theorem family_le {J : Type*} [Fintype J] (A : J → Set Ω) {a : ℝ}
    (h : ∀ i, P (A i) ≤ ENNReal.ofReal a) :
    P {ω | ∃ i, ω ∈ A i} ≤ ENNReal.ofReal (Fintype.card J*a) := by
  simp only [ofPred_exists,ofPred_mem_eq]
  refine (measure_iUnion_le A).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

end NonparametricBayes.KieferCoupling

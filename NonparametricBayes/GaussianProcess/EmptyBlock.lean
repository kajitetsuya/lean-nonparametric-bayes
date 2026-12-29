/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NegativeFlags

/-! # A high probability empty cell below the coverage threshold
Rosa, arXiv:2512.20503v1, Theorem 3. The upper bound involves the actual number of
candidates and a uniform upper bound on their probabilities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram
attribute [local instance] isProbabilityMeasure_sample

theorem le_no_hit {B p : ℝ} (hb : 0 < B) (hp : p ≤ 1/(B+1)) (n : ℕ) :
    exp (-(n/B)) ≤ (1-p)^n := by
  have h : 1/(B+1) < 1 := by rw [div_lt_iff₀ (by positivity)];linarith
  have hu : 0 < 1-p := by linarith
  have he : (1-p)⁻¹ ≤ 1+(1/B) := by
    rw [inv_le_iff_one_le_mul₀ hu]
    have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ B+1 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    field_simp
    linarith
  have hl : -(1/B) ≤ log (1-p) := by linarith [one_sub_inv_le_log_of_pos hu]
  conv_rhs => rw [← exp_log hu,← exp_natCast_mul]
  apply exp_le_exp.mpr
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)

variable {I X : Type*} [Fintype I] [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {A : I → Set X} {B : ℝ}

theorem measureReal_sample_le_exp (ha : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hb : 0 < B) (hp : ∀ i, P.real (A i) ≤ 1/(B+1))
    (hi : 0 < Fintype.card I) (n : ℕ) :
    (sample P n).real (⋃ i, avoid n (A i))ᶜ ≤ exp (n/B) / Fintype.card I := by
  have h : Fintype.card I * exp (-(n/B)) ≤ ∑ i, (sample P n).real (avoid n (A i)) := by
    have hh (i) : exp (-(n/B)) ≤ (sample P n).real (avoid n (A i)) := by
      rw [measureReal_sample_eq P (ha i)]
      exact le_no_hit hb (hp i) n
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hu : 0 < (Fintype.card I:ℝ) * exp (-(n/B)) := by positivity
  refine (no_flag_le (fun i => measurableSet_avoid (n := n) (ha i))
    (fun i j h => measureReal_sample_le P (ha i) (ha j) (hd i j h) n) (hu.trans_le h)).trans ?_
  apply (one_div_le_one_div_of_le hu h).trans_eq
  rw [exp_neg]
  field_simp

end NonparametricBayes.UnseenBasis

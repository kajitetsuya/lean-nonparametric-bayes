/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The mean of a maximum from bounds for Laplace transforms
For finitely many functions on a space of total mass at most one, bounds for the Laplace transforms at the points t and -t give a bound for the mean of the largest absolute value. The bound is (log(2N)+c+1)/t for N functions. Castillo and van der Pas, arXiv:2005.02889v3, use this argument on each level of a wavelet expansion.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.LevelMaximum

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]

theorem lintegral_max_le {μ : Measure Θ} (hμ : μ univ ≤ 1) {X : ι → Θ → ℝ} (hX : ∀ i, Measurable (X i)) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ Real.log (2*Fintype.card ι)+c) (hι : 0 < Fintype.card ι)
    (h₁ : ∀ i, ∫⁻ θ, ENNReal.ofReal (Real.exp (t*X i θ)) ∂μ ≤ ENNReal.ofReal (Real.exp c)) (h₂ : ∀ i, ∫⁻ θ, ENNReal.ofReal (Real.exp (-(t*X i θ))) ∂μ ≤ ENNReal.ofReal (Real.exp c)) {M : Θ → ℝ} (hM : ∀ θ, ∃ i, M θ ≤ |X i θ|) :
    ∫⁻ θ, ENNReal.ofReal (M θ) ∂μ ≤ ENNReal.ofReal ((Real.log (2*Fintype.card ι)+c+1)/t) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  set a : ℝ := Real.log (2*Fintype.card ι)+c
  have m₁ (i : ι) : Measurable fun θ => ENNReal.ofReal (Real.exp (t*X i θ)) := (Real.measurable_exp.comp ((hX i).const_mul t)).ennreal_ofReal
  have m₂ (i : ι) : Measurable fun θ => ENNReal.ofReal (Real.exp (-(t*X i θ))) := (Real.measurable_exp.comp ((hX i).const_mul t).neg).ennreal_ofReal
  let g : Θ → ℝ≥0∞ := fun θ => ∑ i, (ENNReal.ofReal (Real.exp (t*X i θ))+ENNReal.ofReal (Real.exp (-(t*X i θ))))
  have mg : Measurable g := Finset.measurable_fun_sum _ fun i _ => (m₁ i).add (m₂ i)
  have hp (θ : Θ) : ENNReal.ofReal (M θ) ≤ ENNReal.ofReal (a/t)+ENNReal.ofReal (Real.exp (-a)/t)*g θ := by
    obtain ⟨i,hi⟩ := hM θ
    have h₃ : Real.exp (t*|X i θ|) ≤ Real.exp (t*X i θ)+Real.exp (-(t*X i θ)) := by
      rcases abs_cases (X i θ) with ⟨h,-⟩ | ⟨h,-⟩
      · rw [h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [h,mul_neg]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    have h₄ : t*|X i θ| ≤ a+Real.exp (-a)*Real.exp (t*|X i θ|) := by
      have := Real.add_one_le_exp (-a+t*|X i θ|)
      rw [Real.exp_add] at this
      linarith
    have h₅ : M θ ≤ a/t+Real.exp (-a)/t*(Real.exp (t*X i θ)+Real.exp (-(t*X i θ))) := by
      refine hi.trans ?_
      rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ ht,mul_comm]
      exact h₄.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (Real.exp_nonneg _)))
    have h₆ : ENNReal.ofReal (Real.exp (t*X i θ))+ENNReal.ofReal (Real.exp (-(t*X i θ))) ≤ g θ := Finset.single_le_sum (f := fun i => ENNReal.ofReal (Real.exp (t*X i θ))+ENNReal.ofReal (Real.exp (-(t*X i θ)))) (fun _ _ => zero_le) (Finset.mem_univ i)
    refine (ENNReal.ofReal_le_ofReal h₅).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
    rw [ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) ht.le),ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact mul_le_mul' le_rfl h₆
  have hg : ∫⁻ θ, g θ ∂μ ≤ ENNReal.ofReal (2*Fintype.card ι*Real.exp c) := by
    have m₃ (i : ι) : Measurable fun θ => ENNReal.ofReal (Real.exp (t*X i θ))+ENNReal.ofReal (Real.exp (-(t*X i θ))) := (m₁ i).add (m₂ i)
    change ∫⁻ θ, ∑ i, (ENNReal.ofReal (Real.exp (t*X i θ))+ENNReal.ofReal (Real.exp (-(t*X i θ)))) ∂μ ≤ _
    rw [lintegral_finsetSum _ fun i _ => m₃ i]
    calc ∑ i, ∫⁻ θ, (ENNReal.ofReal (Real.exp (t*X i θ))+ENNReal.ofReal (Real.exp (-(t*X i θ)))) ∂μ ≤ ∑ _i : ι, ENNReal.ofReal (2*Real.exp c) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_add_left (m₁ i),two_mul,ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
          exact add_le_add (h₁ i) (h₂ i)
      _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
  have he : Real.exp (-a)/t*(2*Fintype.card ι*Real.exp c) = 1/t := by
    have h₇ : Real.exp a = 2*Fintype.card ι*Real.exp c := by rw [Real.exp_add,Real.exp_log (by positivity)]
    rw [← h₇,div_mul_eq_mul_div,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc ∫⁻ θ, ENNReal.ofReal (M θ) ∂μ ≤ ∫⁻ θ, (ENNReal.ofReal (a/t)+ENNReal.ofReal (Real.exp (-a)/t)*g θ) ∂μ := lintegral_mono hp
    _ = ENNReal.ofReal (a/t)*μ univ+ENNReal.ofReal (Real.exp (-a)/t)*∫⁻ θ, g θ ∂μ := by
        rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul _ mg]
    _ ≤ ENNReal.ofReal (a/t)+ENNReal.ofReal (1/t) := by
        refine add_le_add (mul_le_of_le_one_right zero_le hμ) ((mul_le_mul' le_rfl hg).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) ht.le),he]
    _ = _ := by rw [← ENNReal.ofReal_add (div_nonneg hc ht.le) (one_div_nonneg.mpr ht.le),← add_div]

end NonparametricBayes.LevelMaximum
end

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.QuarterPower
public import NonparametricBayes.Divergence.RatioCap
public import NonparametricBayes.Hellinger.TailIntegration

/-! # A quarter moment of the likelihood ratio
GV (2017), Problem 8.6, p. 230. No positive lower bound on the
likelihood ratio is required. The essential cap includes singular mass.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem quarter_moment_affine_le (h : P ≪ Q) {M : ℝ} (hm : 1 ≤ M)
    (hc : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ M) :
    (∫⁻ x, ENNReal.ofReal (exp ((1/4)*llr P Q x)) ∂P) + ENNReal.ofReal (1/4) ≤
      ENNReal.ofReal (5/4) + ENNReal.ofReal ((5/8)*M) * hellingerSq P Q := by
  have hp : 0 < M := by linarith
  let f := fun x => ENNReal.ofReal ((P.rnDeriv Q x).toReal * exp ((1/4)*llr P Q x))
  have h1 : Measurable f := by unfold f; fun_prop
  have h2 : Measurable (fun x => ENNReal.ofReal (5/4) * P.rnDeriv Q x) := by fun_prop
  rw [lintegral_ofReal_eq_lintegral_density h (by fun_prop),
    hellingerSq_eq_lintegral_of_ac h]
  have hq : ENNReal.ofReal (1/4) = ∫⁻ _ : X, ENNReal.ofReal (1/4) ∂Q := by simp
  have hr : ENNReal.ofReal (5/4) = ∫⁻ x, ENNReal.ofReal (5/4) * P.rnDeriv Q x ∂Q := by
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),Measure.lintegral_rnDeriv h]
    simp
  rw [hq,hr,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left h2]
  change (∫⁻ x, f x ∂Q) + _ ≤ _
  rw [← lintegral_add_left h1]
  refine lintegral_mono_ae ?_
  filter_upwards [hc,Measure.rnDeriv_ne_top P Q] with x hx ht
  have hh := ENNReal.ofReal_le_ofReal (quarter_remainder_le ENNReal.toReal_nonneg hm hx)
  rw [ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/4),
    ENNReal.ofReal_toReal ht,ENNReal.ofReal_mul (by positivity : 0 ≤ (5/8)*M)] at hh
  exact hh

theorem absolutelyContinuous_and_lintegral_le_ofReal_exp {u : ℝ} (hu : 0 ≤ u)
    (h : likelihoodCap P Q * hellingerSq P Q ≤ ENNReal.ofReal u) :
    P ≪ Q ∧ (∫⁻ x, ENNReal.ofReal (exp ((1/4)*llr P Q x)) ∂P) ≤
      ENNReal.ofReal (exp ((5/8)*u)) := by
  have ht : likelihoodCap P Q ≠ ∞ := by
    intro he
    have hz : hellingerSq P Q ≠ 0 := fun h0 => (cap_lt_top_of_hellinger_zero h0).ne he
    rw [he,ENNReal.top_mul hz] at h
    exact ENNReal.ofReal_ne_top (top_unique h)
  have hm : 1 ≤ (likelihoodCap P Q).toReal := by
    simpa using ENNReal.toReal_mono ht (one_le_likelihoodCap P Q)
  have ha := absolutelyContinuous_of_cap_ne_top ht
  have hh := quarter_moment_affine_le ha hm
    ((ae_le_likelihoodCap P Q).mono fun _ hx => ENNReal.toReal_mono ht hx)
  refine ⟨ha,?_⟩
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := (1:ℝ)/4))
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/8),ENNReal.ofReal_toReal ht,mul_assoc] at hh
  refine hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h zero_le)).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/8),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ((5/8)*u)])

end NonparametricBayes

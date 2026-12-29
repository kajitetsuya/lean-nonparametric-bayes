/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InverseExcess

/-! # Transferring a second log moment
GV (2017), Theorem 7.1, pp. 165–166, final assertion.
The comparison density and its reciprocal need finite first
moments under the target. No log moment formula is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem log_square_exponential_le (z : ℝ) :
    z^2 ≤ 4 * (Real.exp z + Real.exp (-z)) := by
  have hs (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ 4*Real.exp x := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ x/2)
      (show x/2 ≤ Real.exp (x/2) by linarith [Real.add_one_le_exp (x/2)]) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at ht
    linarith
  rcases le_total 0 z with h|h
  · linarith [hs z h,Real.exp_pos (-z)]
  have hu := hs (-z) (by linarith)
  rw [neg_sq] at hu
  linarith [Real.exp_pos z]

theorem logMoment_ne_top_of_reciprocal {X : Type*} [MeasurableSpace X]
    {P Q μ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
    (hp : logMoment P μ 2 ≠ ∞) (hq : Q ≪ μ)
    (hi : (∫⁻ x, Q.rnDeriv μ x ∂P) ≠ ∞)
    (hj : (∫⁻ x, (Q.rnDeriv μ x)⁻¹ ∂P) ≠ ∞) :
    logMoment P Q 2 ≠ ∞ := by
  have ha : P ≪ μ := by
    by_contra h
    simp [logMoment,h] at hp
  have hu : ∀ᵐ x ∂P, 0 < Q.rnDeriv μ x :=
    (ae_lt_top (show Measurable (fun x => (Q.rnDeriv μ x)⁻¹) from
      (Measure.measurable_rnDeriv _ _).inv) hj).mono fun _ hx => ENNReal.inv_lt_top.mp hx
  have hd : P ≪ Q := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hq]
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro A hA
    have hv := (ae_withDensity_iff (p := fun x => x ∈ A) (Measure.measurable_rnDeriv Q μ)).mp hA
    filter_upwards [ha.ae_le hv,hu] with x hx hy using hx hy.ne'
  rw [logMoment,ite_eq_left hd]
  let B := fun x => ENNReal.ofReal (|llr P μ x|^(2:ℝ))
  have hm : Measurable B := by unfold B;fun_prop
  have hb : (∫⁻ x, B x ∂P) ≠ ∞ := by
    rw [logMoment,ite_eq_left ha] at hp
    exact hp
  let g := fun x => ENNReal.ofReal 2 * B x +
    ENNReal.ofReal 8 * (Q.rnDeriv μ x + (Q.rnDeriv μ x)⁻¹)
  have ht : (∫⁻ x, g x ∂P) ≠ ∞ := by
    unfold g
    rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal 2 * B x) from measurable_const.mul hm),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (Measure.measurable_rnDeriv Q μ)]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hi,hj⟩)⟩
  refine ne_top_of_le_ne_top ht (lintegral_mono_ae ?_)
  filter_upwards [hd.ae_le (Measure.rnDeriv_eq_div ha hq),Measure.rnDeriv_pos ha,
    ha.ae_le (Measure.rnDeriv_lt_top P μ),hu,ha.ae_le (Measure.rnDeriv_lt_top Q μ)]
      with x hx hu' hv h1 h2
  have hn := ENNReal.toReal_pos h1.ne' h2.ne
  have he : llr P Q x = llr P μ x - Real.log (Q.rnDeriv μ x).toReal := by
    simp only [llr_def]
    rw [hx,ENNReal.toReal_div,Real.log_div (ENNReal.toReal_pos hu'.ne' hv.ne).ne' hn.ne']
  have ha' := log_square_exponential_le (Real.log (Q.rnDeriv μ x).toReal)
  rw [Real.exp_neg,Real.exp_log hn] at ha'
  have hb' : (llr P Q x)^2 ≤ 2*(llr P μ x)^2 +
      8*((Q.rnDeriv μ x).toReal+((Q.rnDeriv μ x)⁻¹).toReal) := by
    rw [he,ENNReal.toReal_inv]
    nlinarith [sq_nonneg (llr P μ x+Real.log (Q.rnDeriv μ x).toReal)]
  have hh := ENNReal.ofReal_le_ofReal hb'
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h2.ne,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h1.ne')] at hh
  simpa only [g,B,Real.rpow_two,sq_abs] using hh

end NonparametricBayes

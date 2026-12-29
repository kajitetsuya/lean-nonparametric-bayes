/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BetaSquare
public import NonparametricBayes.Dirichlet.GammaTransform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Characterizing a normal by symmetry and squared radius
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The half-square is a unit-rate gamma of shape one half.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology

theorem normal_half_mgf {t : ℝ} (ht : t < 1) :
    mgf (fun x => x^2/2) (gaussianReal 0 1) t = ((1-t) ^ (half:ℝ))⁻¹ := by
  let b := (1-t)/2
  have hb : 0 < b := by unfold b;linarith
  have hf (z : ℝ) : gaussianPDFReal 0 1 z • exp (t*(z^2/2)) =
      (√(2*π))⁻¹ * exp (-b*z^2) := by
    rw [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,
      sub_zero,mul_assoc,← exp_add]
    congr 2
    unfold b
    ring
  rw [mgf,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [hf]
  rw [integral_const_mul,integral_gaussian,← div_eq_inv_mul,← sqrt_div (by positivity)]
  change _ = ((1-t)^((1:ℝ)/2))⁻¹
  rw [← sqrt_eq_rpow,← sqrt_inv]
  congr 1
  unfold b
  have h := sub_pos.mpr ht
  field_simp

theorem map_eq_gammaCell :
    (gaussianReal 0 1).map (fun x => x^2/2) = gammaCell half := by
  refine Eq.trans ?_ (Measure.map_id (μ := gammaCell half))
  apply law_eq_of_mgf_near_zero (by fun_prop) measurable_id.aemeasurable
  filter_upwards [gt_mem_nhds zero_lt_one] with t ht
  rw [normal_half_mgf ht,mgf_gammaCell_eq _ ht]
  exact ⟨rfl,(inv_pos.mpr (rpow_pos_of_pos (sub_pos.mpr ht) _)).ne'⟩

def radius (y : ℝ) := √(2*y)

theorem sym_pair_eq (P : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    let Q := P.map (fun x => x^2/2)
    P s + (P.map (fun x => -x)) s =
      (Q.map radius) s + (Q.map (fun y => -radius y)) s := by
  intro Q
  have hm : Measurable radius := by unfold radius;fun_prop
  have hn : Measurable (fun y => -radius y) := hm.neg
  have hq : Measurable (fun x : ℝ => x^2/2) := by fun_prop
  unfold Q
  rw [Measure.map_map hm (by fun_prop),Measure.map_map hn hq,
    Measure.map_apply (by fun_prop) hs,Measure.map_apply (hm.comp hq) hs,
    Measure.map_apply (hn.comp hq) hs]
  have he : ∀ {u : Set ℝ}, MeasurableSet u →
      P u = ∫⁻ x, u.indicator (fun _ => (1:ℝ≥0∞)) x ∂P :=
    fun {_} hu => (lintegral_indicator_one hu).symm
  rw [he hs,he (hs.preimage (show Measurable (fun x : ℝ => -x) by fun_prop)),he (hs.preimage (hm.comp hq)),he (hs.preimage (hn.comp hq)),
    ← lintegral_add_left (measurable_const.indicator hs),
    ← lintegral_add_left (measurable_const.indicator (hs.preimage (hm.comp hq)))]
  apply lintegral_congr
  intro x
  have hr : radius (x^2/2) = |x| := by rw [radius,mul_div_cancel₀ _ (by norm_num),sqrt_sq_eq_abs]
  simp only [indicator,mem_preimage,Function.comp_apply,hr]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,neg_neg,add_comm]

theorem symmetric_normal_eq {P : Measure ℝ} (hs : P.map (fun x => -x) = P)
    (hq : P.map (fun x => x^2/2) = gammaCell half) :
    P = gaussianReal 0 1 := by
  ext s h
  have ha := sym_pair_eq P s h
  have hb := sym_pair_eq (gaussianReal 0 1) s h
  dsimp only at ha hb
  rw [hs,hq,← two_mul] at ha
  rw [gaussianReal_map_neg,neg_zero,map_eq_gammaCell,← two_mul] at hb
  exact (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp (ha.trans hb.symm)

end NonparametricBayes.KieferCoupling

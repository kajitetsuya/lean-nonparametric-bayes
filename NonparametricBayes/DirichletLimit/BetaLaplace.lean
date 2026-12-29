/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadialBounds
public import NonparametricBayes.Dirichlet.DirichletBeta

/-! # Scaled beta transforms and a one-sided tail
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225 and Theorem 2, p. 2228. The denominator shape need not be integral.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

theorem beta_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Integrable (fun v => exp (c*v)) (betaMeasure a b) := by
  have := isProbabilityMeasureBeta ha hb
  refine Integrable.mono' (integrable_const (exp |c|))
    (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
  filter_upwards [betaMeasure_support a b] with v hv
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg hv.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hv.2

theorem integral_betaMeasure_le_exp_cumulant {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (h₀ : 0 ≤ v)
    (h₁ : v < 1) :
    (∫ r, exp (v*b*r) ∂betaMeasure a b) ≤ exp (a*cumulant v) := by
  let s : Fin 2 → ℝ≥0 := ![⟨a,ha.le⟩,⟨b,hb.le⟩]
  let u : Fin 2 → ℝ := ![v,0]
  have hs : 0 < s 0 := ha
  have hsum : ∑ i, s i = s 0 + s 1 := Fin.sum_univ_two _
  have hl := map_dirichletLaw_eq_betaMeasure s 0 hs (show 0 < s 1 from hb) hsum
  change (dirichletLaw s).map (fun p => p 0) = betaMeasure a b at hl
  have hu (i : Fin 2) : |u i| ≤ v := by
    fin_cases i <;> simp [u,abs_of_nonneg h₀,h₀]
  have he : energy s u = a*cumulant v := by
    rw [energy,Fin.sum_univ_two]
    change a*cumulant v+b*cumulant 0 = _
    simp [cumulant]
  have hm : mass s = a+b := by rw [mass,hsum,NNReal.coe_add];rfl
  obtain ⟨hi, hrad⟩ := radial_integrable (α := s) ⟨0,hs⟩ hu h₁
  have hj := (integrable_map_measure (μ := dirichletLaw s) (g := fun r => exp (v*b*r))
    (by apply Measurable.aestronglyMeasurable;fun_prop) (measurable_pi_apply (0 : Fin 2)).aemeasurable)
  rw [← he,← hrad,← hl,integral_map (measurable_pi_apply _).aemeasurable
    (by apply Measurable.aestronglyMeasurable;fun_prop)]
  rw [hl] at hj
  apply integral_mono_ae (hj.mp (beta_integrable ha hb (v*b))) hi
  filter_upwards [dirichletLaw_onFace (a := s) ⟨0,hs⟩] with p hp
  have hv := identity_le ((le_abs_self _).trans_lt ((abs_mix_le hp hu).trans_lt h₁))
  have hx : mix u p = v*p 0 := by simp [mix,Fin.sum_univ_two,u]
  rw [hx] at hv
  simp only [Function.comp_apply,exp_le_exp,hm,hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a+b))
  nlinarith [mul_nonneg ha.le (mul_nonneg h₀ (hp.2 0).1)]

theorem measureReal_betaMeasure_le_exp_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (betaMeasure a b).real {r | 2*(a*log 2+x) ≤ b*r} ≤ exp (-x) := by
  have := isProbabilityMeasureBeta ha hb
  have hi : Integrable (fun r => exp (1/2 * (b*r))) (betaMeasure a b) := by
    simpa only [mul_assoc] using beta_integrable ha hb (1/2*b)
  have h := measure_ge_le_exp_mul_mgf (μ := betaMeasure a b) (X := fun r => b*r)
    (2*(a*log 2+x)) (by norm_num : (0:ℝ) ≤ 1/2) hi
  have he : cumulant (1/2) = log 2 := by
    rw [cumulant,show (1:ℝ)-1/2 = 2⁻¹ by norm_num,log_inv,neg_neg]
  have hj := integral_betaMeasure_le_exp_cumulant ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [he] at hj
  simp only [mul_assoc] at hj
  refine h.trans ((mul_le_mul_of_nonneg_left hj (exp_pos _).le).trans ?_)
  rw [← exp_add]
  exact le_of_eq (by congr 1;ring)

end NonparametricBayes.LaplaceTransform

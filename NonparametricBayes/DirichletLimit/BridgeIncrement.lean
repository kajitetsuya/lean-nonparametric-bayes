/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeModulus
public import NonparametricBayes.DirichletLimit.KieferPullback
public import NonparametricBayes.Mixture.BroadGaussian

/-! # Gaussian increments over arbitrary grid locations
GV (2017), Theorem 12.5, pp. 366–367, Uniform tail at a logarithmic threshold. The variance may vanish, even for different endpoints.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem normal_increment_le {X : Ω → ℝ} (hm : Measurable X) (hg : HasGaussianLaw X P)
    (hz : P[X] = 0) {d : ℝ} (hd : variance X P ≤ d) {m : ℕ} (hm' : 2 ≤ m) :
    P {ω | 4*√(log m)*√d < |X ω|} ≤ ENNReal.ofReal (2*((m:ℝ)^8)⁻¹) := by
  let r := 4*√(log m)*√d
  let v := (variance X P).toNNReal
  have hp : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from hm')
  have hl := log_pos hp
  have hr : 0 ≤ r := by unfold r;positivity
  have he : P {ω | r < |X ω|} = gaussianReal 0 v (Icc (-r) r)ᶜ := by
    have h := hg.map_eq_gaussianReal
    rw [hz] at h
    change _ = gaussianReal 0 (variance X P).toNNReal _
    rw [← h,Measure.map_apply hm measurableSet_Icc.compl]
    congr 1
    ext ω
    simp only [mem_ofPred_eq,mem_preimage,mem_compl_iff,mem_Icc,← abs_le,not_le]
  rw [he]
  rcases eq_or_ne v 0 with hv|hv
  · rw [hv,gaussianReal_zero_var,Measure.dirac_apply' _ measurableSet_Icc.compl,
      indicator_of_notMem (by exact fun h => h ⟨neg_nonpos.mpr hr,hr⟩)]
    exact bot_le
  have hv₀ := pos_iff_ne_zero.mpr hv
  have hh : (v:ℝ) ≤ d := by simpa [v] using hd
  have hd₀ : 0 ≤ d := (variance_nonneg X P).trans hd
  have hx : -(r^2)/(2*v) ≤ -(8*log m) := by
    rw [div_le_iff₀ (by positivity)]
    unfold r
    rw [mul_pow,mul_pow,sq_sqrt hl.le,sq_sqrt (by positivity : 0 ≤ d)]
    nlinarith [mul_le_mul_of_nonneg_left hh hl.le]
  have h := (gaussian_two_tails_le hv₀ hr).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by norm_num : (0:ℝ) ≤ 2))
  rw [exp_neg,show exp (8*log m) = (m:ℝ)^8 by
    rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)]] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal h)

theorem BrownianBridge.increments_le {B : UnitTime → Ω → ℝ} (h : BrownianBridge P B)
    (s t : UnitTime) {m : ℕ} (hm : 2 ≤ m) :
    P {ω | 4*√(log m)*√|(s:ℝ)-t| < |B s ω-B t ω|} ≤
      ENNReal.ofReal (2*((m:ℝ)^8)⁻¹) := by
  obtain ⟨hx,_,_,hg,h₀,hc⟩ := h
  have hi (u) := hg.hasGaussianLaw_eval u
  have hz : (∫ ω, B s ω-B t ω ∂P) = 0 := by
    rw [integral_sub (hi s).integrable (hi t).integrable,h₀,h₀,sub_zero]
  refine normal_increment_le ((hx s).sub (hx t)) hg.hasGaussianLaw_fun_sub hz ?_ hm
  rw [variance_sub (hi s).memLp_two (hi t).memLp_two,
    ← covariance_self (hx s).aemeasurable,← covariance_self (hx t).aemeasurable,hc,hc,hc]
  simp only [kernel,min_self]
  rcases le_total (s:ℝ) t with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [sq_nonneg ((s:ℝ)-t)]
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [sq_nonneg ((s:ℝ)-t)]

end NonparametricBayes.KieferCoupling

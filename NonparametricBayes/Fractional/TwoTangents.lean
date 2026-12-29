/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Update
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Two exponential tangents for normalized updates
GV (2017), (8.57) and Theorem 8.43, pp. 227–228. Pair the two
normalization inequalities before taking expectations. This avoids
any integrability requirement on the logarithm of the evidence.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

def expLoss (d : ℝ≥0∞) : ℝ≥0∞ :=
  if d = ∞ then ∞ else ENNReal.ofReal (exp d.toReal)

theorem measurable_expLoss : Measurable expLoss := by
  unfold expLoss
  exact Measurable.ite (measurableSet_singleton ∞) measurable_const (by fun_prop)

theorem one_le_expLoss (d : ℝ≥0∞) : 1 ≤ expLoss d := by
  unfold expLoss
  split
  · exact le_top
  simp

theorem add_le_expLoss (d : ℝ≥0∞) {m z : ℝ≥0∞} (hm : 0 < m) (hu : m ≤ 1)
    (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) (x : ℝ) :
    d + 2 + ENNReal.ofReal (-x) ≤ z * expLoss d +
      (m * (ENNReal.ofReal (exp (-x)) / z) + ENNReal.ofReal (-log m.toReal)) + ENNReal.ofReal x := by
  by_cases ht : d = ∞
  · simp [ht,expLoss, ENNReal.mul_top hz.1.ne']
  have hmt := hu.trans_lt ENNReal.one_lt_top
  have hp := ENNReal.toReal_pos hm.ne' hmt.ne
  have hq := ENNReal.toReal_pos hz.1.ne' hz.2.ne
  have hl : 0 ≤ -log m.toReal := neg_nonneg.mpr
    (Real.log_nonpos hp.le (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu))
  have ha := Real.add_one_le_exp (d.toReal + log z.toReal)
  have hb := Real.add_one_le_exp (log m.toReal + (-x - log z.toReal))
  rw [Real.exp_add,Real.exp_log hq] at ha
  rw [Real.exp_add,Real.exp_log hp, Real.exp_sub,Real.exp_log hq] at hb
  have hh : d.toReal + 2 + max (-x) 0 ≤ z.toReal * exp d.toReal +
      (m.toReal * (exp (-x)/z.toReal) + -log m.toReal) + max x 0 := by
    rcases le_total x 0 with hx|hx
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
      linarith
    rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    linarith
  have he := ENNReal.ofReal_le_ofReal hh
  repeat' rw [ENNReal.ofReal_add (by positivity) (by positivity)] at he
  rw [ENNReal.ofReal_mul hq.le, ENNReal.ofReal_mul hp.le,
    ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_toReal ht,ENNReal.ofReal_toReal hmt.ne,
    ENNReal.ofReal_toReal hz.2.ne] at he
  simpa [expLoss,ht] using he

variable {Θ : Type*} [MeasurableSpace Θ]

theorem lintegral_weightedUpdate_le {ν F : Measure Θ} [IsProbabilityMeasure F] {w D : Θ → ℝ≥0∞}
    (hw : Measurable w) (hd : Measurable D)
    (hz : (∫⁻ θ, w θ ∂ν) ∈ Ioo (0:ℝ≥0∞) ∞)
    {m : ℝ≥0∞} (hm : 0 < m) (hu : m ≤ 1) (x : ℝ) :
    (∫⁻ θ, D θ ∂weightedUpdate ν w F) + 2 + ENNReal.ofReal (-x) ≤
      (∫⁻ θ, w θ * expLoss (D θ) ∂ν) +
        (m * (ENNReal.ofReal (exp (-x)) / (∫⁻ θ, w θ ∂ν)) +
          ENNReal.ofReal (-log m.toReal)) + ENNReal.ofReal x := by
  let z := ∫⁻ θ, w θ ∂ν
  let u := m * (ENNReal.ofReal (exp (-x)) / z) + ENNReal.ofReal (-log m.toReal)
  have hh : (∫⁻ θ, D θ + 2 + ENNReal.ofReal (-x) ∂weightedUpdate ν w F) ≤
      ∫⁻ θ, z * expLoss (D θ) + u + ENNReal.ofReal x ∂weightedUpdate ν w F :=
    lintegral_mono fun θ => add_le_expLoss (D θ) hm hu hz x
  have he : (∫⁻ θ, z * expLoss (D θ) ∂weightedUpdate ν w F) = ∫⁻ θ, w θ * expLoss (D θ) ∂ν := by
    have hme : Measurable (fun θ => expLoss (D θ)) := measurable_expLoss.comp hd
    rw [lintegral_const_mul z hme,
      weightedUpdate,ite_eq_left hz,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
      ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne,one_mul]
    exact lintegral_withDensity_eq_lintegral_mul ν hw (measurable_expLoss.comp hd)
  repeat' rw [lintegral_add_right _ measurable_const] at hh
  simpa only [he,lintegral_const,measure_univ,mul_one] using hh

end NonparametricBayes

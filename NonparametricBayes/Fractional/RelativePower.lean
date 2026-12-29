/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.DensityPowerUpdate
public import NonparametricBayes.Fractional.LogWeightEvidence
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # Relative fractional weights and extended divergence
Bhattacharya, Pati, and Yang (2019), (2.4), pp. 44–45 and (3.1),
p. 46. The sign of the logarithm is unrestricted, and zero
affinity means infinite divergence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsProbabilityMeasure π]
    {w : X → Θ → ℝ≥0∞} {r : X → ℝ≥0∞} {a : ℝ}

def affinityDivergence (a : ℝ) (b : ℝ≥0∞) : EReal :=
  (↑((1-a)⁻¹) : EReal) * (-ENNReal.log b)

theorem one_sub_le_affinityDivergence_iff {b : ℝ≥0∞} (ha : a < 1) (z : ℝ) :
    (↑(z/(1-a)) : EReal) ≤ affinityDivergence a b ↔ b ≤ ENNReal.ofReal (Real.exp (-z)) := by
  have hp := inv_pos.mpr (sub_pos.mpr ha)
  rw [affinityDivergence,← ENNReal.log_le_log_iff,ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp]
  by_cases hz : b = 0
  · simp [hz,EReal.coe_mul_top_of_pos hp]
  by_cases ht : b = ∞
  · simp [ht,EReal.coe_mul_bot_of_pos hp]
  rw [ENNReal.log_pos_real hz ht,← EReal.coe_neg,← EReal.coe_mul,
    EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,div_eq_inv_mul,
    mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

def relativePower (w : X → Θ → ℝ≥0∞) (r : X → ℝ≥0∞) (a : ℝ) :=
  fun x θ => powerWeight (w x θ / r x) a

theorem relativePower_measurable (hw : Measurable (Function.uncurry w)) (hr : Measurable r) (a : ℝ) :
    Measurable (Function.uncurry (relativePower w r a)) :=
  ((hw.div (hr.comp measurable_fst)).ennreal_toReal.pow_const a).ennreal_ofReal

def relativeDivergence (P : Measure X) (w : X → Θ → ℝ≥0∞) (r : X → ℝ≥0∞) (a : ℝ) (θ : Θ) :=
  affinityDivergence a (∫⁻ x, relativePower w r a x θ ∂P)

theorem logWeightBudget_powerWeight {f : X → ℝ≥0∞} {m : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1)
    (hzero : ∃ g : X → ℝ, Measurable g ∧
      (∀ᵐ x ∂P, f x = ENNReal.ofReal (Real.exp (-g x))) ∧
      (∫⁻ x, ENNReal.ofReal ((g x)^2) ∂P) ≤ ENNReal.ofReal m) :
    LogWeightBudget P (fun x => powerWeight (f x) a) 0 (ENNReal.ofReal m) := by
  obtain ⟨g,hg,he,hv⟩ := hzero
  refine ⟨fun x => a*g x,0,measurable_const.mul hg,le_rfl,?_,?_⟩
  · filter_upwards [he] with x hx
    rw [powerWeight,hx,ENNReal.toReal_ofReal (Real.exp_pos _).le,← Real.exp_mul,
      neg_mul,mul_comm (g x)]
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans hv
  rw [sub_zero,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [ha.1,ha.2])

end NonparametricBayes

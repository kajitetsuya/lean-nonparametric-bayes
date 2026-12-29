/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A pointwise upper bound for contaminated exponential updates
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2. The posterior event may vary with the
sample and the attack. Both envelopes are evaluated on the clean
sample. The evidence need not be bounded below everywhere.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

variable {Θ : Type*} [MeasurableSpace Θ] {prior : Measure Θ} [IsProbabilityMeasure prior]
    {W A : Set Θ} {w f g : Θ → ℝ≥0∞}

/-- The quantity `exp (-t)`, as an extended nonnegative number. -/
def price (t : ℝ) := ENNReal.ofReal (exp (-t))

theorem price_mul (a b : ℝ) : price a * price b = price (a+b) := by
  rw [price,price,price,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_add]

theorem price_positive (a : ℝ) : 0 < price a := ENNReal.ofReal_pos.mpr (exp_pos _)

theorem price_ne_top (a : ℝ) : price a ≠ ∞ := ENNReal.ofReal_ne_top

theorem price_le {a b : ℝ} (h : a ≤ b) : price b ≤ price a :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg h))

omit [IsProbabilityMeasure prior] in
theorem evidence_le {t : ℝ}
    (hw : Measurable w) (hW : MeasurableSet W) (hm : price t ≤ prior W)
    (hg : ∀ θ ∈ W, price (3*t) ≤ w θ + price (5*t)*g θ) :
    price (4*t) ≤ (∫⁻ θ, w θ ∂prior) + price (5*t)*(∫⁻ θ, g θ ∂prior) := by
  rw [show 4*t = 3*t+t by ring,← price_mul]
  refine (mul_le_mul' le_rfl hm).trans ?_
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hW hg) ?_
  rw [lintegral_add_left hw,lintegral_const_mul' _ _ (price_ne_top _)]
  exact add_le_add (setLIntegral_le_lintegral _ _)
    (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))

theorem measure_weightedUpdate_le_price {t : ℝ}
    (hw : Measurable w) (hz : (∫⁻ θ, w θ ∂prior) < ∞)
    (hW : MeasurableSet W) (hm : price t ≤ prior W)
    (hg : ∀ θ ∈ W, price (3*t) ≤ w θ + price (5*t)*g θ)
    (ha : MeasurableSet A) (hf : ∀ θ ∈ A, w θ ≤ price (5*t)*f θ) :
    weightedUpdate prior w prior A ≤ price t *
      ((∫⁻ θ, f θ ∂prior)+(∫⁻ θ, g θ ∂prior)) := by
  have he := evidence_le hw hW hm hg
  have hu : (∫⁻ θ in A, w θ ∂prior) ≤ price (5*t)*(∫⁻ θ, f θ ∂prior) := by
    rw [← lintegral_const_mul' _ _ (price_ne_top _)]
    exact (setLIntegral_mono' ha hf).trans (setLIntegral_le_lintegral _ _)
  apply (ENNReal.mul_le_mul_iff_right (price_positive (4*t)).ne' (price_ne_top _)).mp
  refine (mul_le_mul' he le_rfl).trans ?_
  rw [add_mul,evidence_mul_update_eq ha hz,← mul_assoc,price_mul,
    show 4*t+t = 5*t by ring,mul_add]
  exact add_le_add hu (mul_le_of_le_one_right' prob_le_one)

theorem price_three_mul_le {t l q : ℝ} (h : -(3*t) ≤ l ∨ 2*t ≤ q) :
    price (3*t) ≤ ENNReal.ofReal (exp l) + price (5*t)*ENNReal.ofReal (exp q) := by
  rcases h with h|h
  · exact (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)).trans le_self_add
  refine le_trans ?_ le_add_self
  unfold price
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

end NonparametricBayes.RobustRegression

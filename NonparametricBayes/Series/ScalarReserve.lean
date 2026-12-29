/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ScalarSpill

/-! # Evidence reserves from one-sided prior mass
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10. Either sign of the sensitivity
is allowed. A two-sided local reserve replaces global symmetry.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {M : Measure ℝ} [IsProbabilityMeasure M] {t y g a b : ℝ}

omit [IsProbabilityMeasure M] in
theorem ofReal_le_lintegral_likelihood {S : Set ℝ} (hs : MeasurableSet S)
    (h : ∀ f ∈ S, b ≤ score t y f) :
    ENNReal.ofReal (exp b) * M S ≤ ∫⁻ f, likelihood t y f ∂M := by
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' hs fun f hf =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (h f hf))).trans (setLIntegral_le_lintegral _ _)

/-- The law of `s * z` when `z` has law `H`. -/
def scaleLaw (H : Measure ℝ) (s : ℝ) := H.map (fun z => s*z)

theorem isProbabilityMeasure_scaleLaw (H : Measure ℝ) [IsProbabilityMeasure H] (s : ℝ) :
    IsProbabilityMeasure (scaleLaw H s) :=
  by
    constructor
    rw [scaleLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

attribute [local instance] isProbabilityMeasure_scaleLaw

/-- A lower bound for the evidence based on the prior mass on each side of zero. -/
def reserve (H : Measure ℝ) (b : ℝ) :=
  ENNReal.ofReal (exp (-(b^2/2))) * min (H (Icc 0 1)) (H (Icc (-1) 0))

theorem reserve_pos {H : Measure ℝ} (h₁ : 0 < H (Icc 0 1)) (h₂ : 0 < H (Icc (-1) 0))
    (b : ℝ) : 0 < reserve H b :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' (lt_min h₁ h₂).ne'

theorem reserve_le_lintegral_scaleLaw (H : Measure ℝ) [IsProbabilityMeasure H] {s : ℝ}
    (ht : |t*s| ≤ b) (y : ℝ) :
    reserve H b ≤ ∫⁻ f, likelihood t y f ∂scaleLaw H s := by
  let S := {f | 0 ≤ y*(t*f) ∧ |t*f| ≤ b}
  have hm : MeasurableSet S :=
    (measurableSet_le (measurable_const (a := (0:ℝ)))
      (show Measurable (fun f => y*(t*f)) by fun_prop)).inter
        (measurableSet_le (show Measurable (fun f => |t*f|) by fun_prop) (measurable_const (a := b)))
  refine le_trans ?_ (ofReal_le_lintegral_likelihood (b := -(b^2/2)) hm (fun f hf => ?_))
  · unfold reserve
    refine mul_le_mul' le_rfl ?_
    rw [scaleLaw,Measure.map_apply (by fun_prop) hm]
    have aux (z : ℝ) (hz : |z| ≤ 1) (he : 0 ≤ y*(t*s)*z) :
        z ∈ (fun z => s*z) ⁻¹' S := by
      change 0 ≤ y*(t*(s*z)) ∧ |t*(s*z)| ≤ b
      rw [← mul_assoc t,← mul_assoc y,abs_mul]
      exact ⟨he,(mul_le_of_le_one_right (abs_nonneg _) hz).trans ht⟩
    rcases le_total 0 (y*(t*s)) with hp|hp
    · exact (min_le_left _ _).trans (measure_mono fun z hz =>
        aux z (by rw [abs_of_nonneg hz.1];exact hz.2) (mul_nonneg hp hz.1))
    exact (min_le_right _ _).trans (measure_mono fun z hz =>
      aux z (by rw [abs_of_nonpos hz.2];linarith [hz.1]) (mul_nonneg_of_nonpos_of_nonpos hp hz.2))
  · unfold score
    nlinarith [hf.1,pow_le_pow_left₀ (abs_nonneg _) hf.2 2,sq_abs (t*f)]

theorem scaled_spill_le {H : Measure ℝ} [IsProbabilityMeasure H] {s : ℝ}
    (ht : |t*s| ≤ b) (ha : 1 ≤ a) {G : ℝ → ℝ≥0∞} (hg : Measurable G)
    (hf : ∀ f, G f ≠ 0 → 4*a^2*|t*g| ≤ |t*f|) :
    (∫⁻ y in good (t*g) a, ∫⁻ f, G f ∂reverseLaw (scaleLaw H s) t y ∂observe t g) ≤
      (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) * ∫⁻ f, G f ∂scaleLaw H s) :=
  posterior_spill_le ha hg hf (fun y _ => reserve_le_lintegral_scaleLaw H ht y)

end NonparametricBayes.HeavyTailedSeries

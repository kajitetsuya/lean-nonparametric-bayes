/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.MissingScale

/-! # A shrinking sieve containing every bounded local shift
GV (2017), Theorems 12.8–9, pp. 371–376. The singleton nuisance imposes no image loss. The prior is fixed and positive at the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

/-- The points with `(s * x) ^ 2 ≤ s`, a neighborhood of zero that shrinks more slowly than the
local scale. -/
def window (s : ℝ) := {x : ℝ | (s*x)^2 ≤ s}

theorem measurableSet_window (s : ℝ) : MeasurableSet (window s) :=
  measurableSet_le (by fun_prop) measurable_const

theorem zero_mem_window {s : ℝ} (hs : 0 < s) : 0 ∈ window s := by
  simp [window,hs.le]

theorem mem_window_iff_sq_le {s x : ℝ} (hs : 0 < s) : x/s ∈ window s ↔ x^2 ≤ s := by
  simp only [window,mem_ofPred_eq,mul_div_cancel₀ _ hs.ne']

theorem eventually_window_shrinks_lt {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ x ∈ window s, |x| < δ := by
  filter_upwards [eventually_gt_atTop (δ^2)⁻¹] with s hs
  have hp := lt_trans (by positivity) hs
  intro x hx
  change (s*x)^2 ≤ s at hx
  have hh : s*x^2 ≤ 1 := by rw [mul_pow] at hx;apply le_of_mul_le_mul_left _ hp;linarith
  have hu := (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < δ^2)).mp hs
  exact lt_of_not_ge fun he => by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le he 2) hp.le
    rw [sq_abs] at this
    nlinarith

theorem coordinateRisk_le (s : ℝ) :
    coordinateRisk 0 0 1 (var s 1) ≤ 2*(var s 1:ℝ) := by
  let v := var s 1
  have h₁ : (shrinkVariance 1 v:ℝ) ≤ v := by
    simp only [shrinkVariance,NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_add,one_mul]
    exact div_le_self (by positivity) (by simp)
  have h₂ : shrinkage 1 v ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have h₀ : 0 ≤ shrinkage 1 v := by unfold shrinkage;positivity
  change coordinateRisk 0 0 1 v ≤ 2*(v:ℝ)
  simp only [coordinateRisk,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₂ 2) v.coe_nonneg]

theorem window_mass_le {s : ℝ} (hs : 0 < s) :
    (∫⁻ y, exactPosterior s y (window s)ᶜ ∂nullLaw s) ≤ ENNReal.ofReal (2/s) := by
  let f := fun x : ℝ => ENNReal.ofReal ((x-0)^2)
  have hm : Measurable f := by unfold f;fun_prop
  have h (y) : exactPosterior s y (window s)ᶜ ≤ ENNReal.ofReal s * ∫⁻ x,
      f x ∂exactPosterior s y := by
    have ht : (window s)ᶜ ⊆ {x | ENNReal.ofReal s⁻¹ ≤ f x} := by
      intro x hx
      change ¬ (s*x)^2 ≤ s at hx
      unfold f
      simp only [mem_ofPred_eq,sub_zero]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_le_iff_one_le_mul₀ hs]
      apply le_of_mul_le_mul_left _ hs
      rw [mul_pow] at hx
      linarith
    refine (measure_mono ht).trans ?_
    have hu := mul_meas_ge_le_lintegral (μ := exactPosterior s y) hm (ENNReal.ofReal s⁻¹)
    refine le_trans ?_ (mul_le_mul_right hu (ENNReal.ofReal s))
    rw [← mul_assoc,← ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : (∫⁻ y, ∫⁻ x, f x ∂exactPosterior s y ∂nullLaw s) =
      ENNReal.ofReal (coordinateRisk 0 0 1 (var s 1)) :=
        lintegral_gaussianReal_eq_ofReal_coordinateRisk _ _ _ _
  rw [he,← ENNReal.ofReal_mul hs.le]
  refine ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (coordinateRisk_le s) hs.le).trans_eq ?_)
  rw [variance_eq one_pos,mul_one]
  field_simp

theorem tendsto_window_mass :
    Tendsto (fun s : ℝ => ∫⁻ y, exactPosterior s y (window s)ᶜ ∂nullLaw s) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id)
  rw [ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => bot_le) ((eventually_gt_atTop 0).mono fun _ hs => window_mass_le hs)

end NonparametricBayes.LocalAsymptoticNormality

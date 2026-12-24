/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Dirichlet
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Lower bounds on shifted gamma intervals
Quantitative ingredient for GV (2017), Lemma G.13, p. 568.
The shape exponent can be any positive real bound M.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

/-- A common upper bound for the shifted gamma normalization. -/
theorem gamma_shift_bounded {M : ℝ} (hM : 0 < M) :
    ∃ G : ℝ, 0 < G ∧ ∀ a : ℝ, 0 < a → a ≤ M → Real.Gamma (a+1) ≤ G := by
  have hc : ContinuousOn Real.Gamma (Icc 1 (M+1)) := by
    intro t ht
    refine (Real.differentiableAt_Gamma (fun n => ?_)).continuousAt.continuousWithinAt
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith [ht.1]
  obtain ⟨t,ht,hh⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : (1 : ℝ) ≤ M+1)) hc
  exact ⟨Real.Gamma t, Real.Gamma_pos_of_pos (zero_lt_one.trans_le ht.1),
    fun a ha h => hh (show a+1 ∈ Icc 1 (M+1) from ⟨by linarith,by linarith⟩)⟩

/-- Uniform density bound on an interval bounded away from zero. -/
theorem gammaCell_density_lower {a δ M G t : ℝ} (ha : 0 < a) (hm : a ≤ M)
    (hg : Real.Gamma (a+1) ≤ G) (hd : 0 < δ) (he : δ ≤ 1)
    (hl : δ/2 ≤ t) (hu : t ≤ 2) :
    ENNReal.ofReal (a/G * ((δ/2)^M / 2) * Real.exp (-2)) ≤ gammaPDF a 1 t := by
  have ht : 0 < t := by linarith
  have hg' := Real.Gamma_pos_of_pos (show 0 < a+1 by linarith)
  have hG := hg'.trans_le hg
  have hga := Real.Gamma_pos_of_pos ha
  have h₁ : a/G ≤ 1/Real.Gamma a := by
    rw [Real.Gamma_add_one ha.ne'] at hg
    exact (div_le_div_iff₀ hG hga).mpr (by simpa using hg)
  have h₂ : (δ/2)^M / 2 ≤ t ^ (a-1) := by
    rw [Real.rpow_sub_one ht.ne']
    have hh := Real.rpow_le_rpow_of_exponent_ge (half_pos hd)
      (show δ/2 ≤ 1 by linarith) hm
    exact div_le_div₀ (by positivity) (hh.trans (Real.rpow_le_rpow (by positivity) hl ha.le))
      ht hu
  rw [gammaPDF_of_nonneg ht.le, Real.one_rpow, one_mul]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

theorem gammaCell_interval_lower {a : ℝ≥0} {x δ M G : ℝ} (ha : 0 < a)
    (hm : (a : ℝ) ≤ M) (hg : Real.Gamma (a+1) ≤ G) (hx : x ∈ Icc 0 1)
    (hd : 0 < δ) (he : δ ≤ 1) :
    ENNReal.ofReal ((a:ℝ)/G * ((δ/2)^M / 2) * Real.exp (-2) * (δ/4)) ≤
      gammaCell a (Ioo (x+3*δ/4) (x+δ)) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  rw [gammaCell, ite_eq_right ha.ne', gammaMeasure, withDensity_apply _ measurableSet_Ioo,
    ENNReal.ofReal_mul' (by positivity : 0 ≤ δ/4)]
  have hw : volume (Ioo (x+3*δ/4) (x+δ)) = ENNReal.ofReal (δ/4) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [← hw, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ioo ?_
  intro t ht
  exact gammaCell_density_lower hp hm hg hd he (by linarith [ht.1,hx.1])
    (by linarith [ht.2,hx.2])

end NonparametricBayes

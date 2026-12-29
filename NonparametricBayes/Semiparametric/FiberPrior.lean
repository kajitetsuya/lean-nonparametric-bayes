/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FiberComparison

/-! # Combine relative prior and integrated likelihood errors
GV (2017), Theorem 12.8, (12.9), pp. 371–372. The comparison uses the retained likelihood integral, with no evaluation of the derivative on an unrelated fiber.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {L L₀ u u₀ : ℝ≥0∞} {q x y z w κ : ℝ}

theorem multiply_bounds
    (he : ENNReal.ofReal (1-κ)*tilt (q-x)*L₀ ≤ L ∧ L ≤ tilt (q+x)*L₀)
    (hu : tilt (-y)*u₀ ≤ u ∧ u ≤ tilt y*u₀) (ht : x+y ≤ z) :
    ENNReal.ofReal (1-κ)*tilt (q-z)*(u₀*L₀) ≤ u*L ∧
      u*L ≤ tilt (q+z)*(u₀*L₀) := by
  constructor
  · refine le_trans ?_ (mul_le_mul hu.1 he.1 bot_le bot_le)
    have hh : tilt (q-z) ≤ tilt (-y)*tilt (q-x) := by
      rw [← tilt_add];exact tilt_mono (by linarith)
    exact (mul_le_mul_left (mul_le_mul_right hh _) _).trans_eq (by ac_rfl)
  refine (mul_le_mul hu.2 he.2 bot_le bot_le).trans ?_
  have hh : tilt y*tilt (q+x) ≤ tilt (q+z) := by
    rw [← tilt_add];exact tilt_mono (by linarith)
  exact le_trans (le_of_eq (by ac_rfl)) (mul_le_mul_left hh (u₀*L₀))

theorem cancel_anchor_bounds {K : ℝ≥0∞} (hk : K*(u₀*L₀) = 1)
    (he : ENNReal.ofReal (1-κ)*tilt (q-z)*(u₀*L₀) ≤ u*L ∧
      u*L ≤ tilt (q+z)*(u₀*L₀)) :
    ENNReal.ofReal (1-κ)*tilt (q-z) ≤ K*(u*L) ∧ K*(u*L) ≤ tilt (q+z) := by
  have h (v : ℝ≥0∞) : K*(v*(u₀*L₀)) = v := by rw [mul_left_comm,hk,mul_one]
  exact ⟨(h _).symm.trans_le (mul_le_mul_right he.1 K),
    (mul_le_mul_right he.2 K).trans_eq (h _)⟩

def Flat (u : ℝ → ℝ≥0∞) (u₀ : ℝ≥0∞) (A : Set ℝ) (y : ℝ) :=
  ∀ t ∈ A, tilt (-y)*u₀ ≤ u t ∧ u t ≤ tilt y*u₀

theorem continuous_flat {p : ℝ → ℝ} {θ : ℝ}
    (h : ContinuousAt p θ) (hp : 0 < p θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in nhds θ, tilt (-ε)*ENNReal.ofReal (p θ) ≤ ENNReal.ofReal (p t) ∧
      ENNReal.ofReal (p t) ≤ tilt ε*ENNReal.ofReal (p θ) := by
  have hl : exp (-ε)*p θ < p θ := mul_lt_of_lt_one_left hp
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  have hu : p θ < exp ε*p θ := lt_mul_of_one_lt_left hp (one_lt_exp_iff.mpr he)
  filter_upwards [h.eventually (le_mem_nhds hl),h.eventually (ge_mem_nhds hu)] with t ht ht'
  rw [tilt,tilt,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le]
  exact ⟨ENNReal.ofReal_le_ofReal ht,ENNReal.ofReal_le_ofReal ht'⟩

end NonparametricBayes.LocalAsymptoticNormality

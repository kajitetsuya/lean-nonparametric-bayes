/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BallCutoff

/-! # Quantile bounds and calibration of posterior balls
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (3.1)–(3.2), p. 7. Expected squared radius controls every fixed upper quantile, independent of the center.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
variable {w : ℕ → ℝ≥0} {p : ℝ}

theorem energy_trace (hw : Summable fun i => (w i:ℝ)) :
    (∫⁻ z, energy w z ∂standard ℕ) = ENNReal.ofReal (∑' i, (w i:ℝ)) := by
  rw [energy_mean,ENNReal.ofReal_tsum_of_nonneg (fun i => (w i).coe_nonneg) hw]
  simp

theorem upper_cutoff (hw : Summable fun i => (w i:ℝ)) (hp : p ∈ Ioo (0:ℝ) 1)
    {x : ℝ} (hx : 0 < x) (he : ∑' i, (w i:ℝ) ≤ (1-p)*x) :
    cutoff w p ≤ x := by
  have hm : Measurable (energy w) := Measurable.tsum fun i => by fun_prop
  let S := {z | radial w z ≤ x}
  have hs : MeasurableSet S := measurableSet_le (radial_measurable w) measurable_const
  have ht : standard ℕ Sᶜ ≤ ENNReal.ofReal (1-p) := by
    have hh := meas_ge_le_lintegral_div (μ := standard ℕ) hm.aemeasurable
      (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top
    rw [energy_trace hw,← ENNReal.ofReal_div_of_pos hx] at hh
    refine le_trans (measure_mono ?_) (hh.trans
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hx).mpr he)))
    intro z hz
    change ENNReal.ofReal x ≤ energy w z
    exact (ENNReal.ofReal_le_ofReal (le_of_not_ge
      (show ¬ (energy w z).toReal ≤ x from hz))).trans ENNReal.ofReal_toReal_le
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)] at hh
  change (standard ℕ).real Sᶜ ≤ 1-p at hh
  rw [measureReal_compl hs,probReal_univ] at hh
  exact (cutoff_le w hp x).mpr (by change p ≤ (standard ℕ).real S;linarith)

def ball (m : Seq) (r : ℝ≥0∞) := {x | sequenceLoss m x ≤ r}

theorem ball_measurable (m : Seq) (r : ℝ≥0∞) : MeasurableSet (ball m r) :=
  measurableSet_le (Measurable.tsum fun i => by fun_prop) measurable_const

def draw (m : Seq) (w : ℕ → ℝ≥0) := affine m (fun i => √(w i:ℝ))

theorem draw_law (m : Seq) (w : ℕ → ℝ≥0) :
    MeasurePreserving (draw m w) (standard ℕ) (sequenceLaw m w) := by
  have he : (fun i => squared (√(w i:ℝ))) = w :=
    funext fun i => NNReal.eq (sq_sqrt (w i).coe_nonneg)
  have ht := affine_law m (fun i => √(w i:ℝ))
  rw [he] at ht
  exact ht

theorem ball_content (m : Seq) (w : ℕ → ℝ≥0) (r : ℝ≥0∞) :
    sequenceLaw m w (ball m r) = standard ℕ {z | energy w z ≤ r} := by
  rw [← (draw_law m w).map_eq,Measure.map_apply (draw_law m w).measurable (ball_measurable _ _)]
  congr 1
  ext z
  change sequenceLoss m (draw m w z) ≤ r ↔ _
  have hh : sequenceLoss m (draw m w z) = energy w z := by
    apply tsum_congr
    intro i
    simp only [draw,affine,add_sub_cancel_left,mul_pow,sq_sqrt (w i).coe_nonneg]
  rw [hh]
  rfl

theorem exact_ball (m : Seq) (h₀ : 0 < w 0) (hw : Summable fun i => (w i:ℝ))
    (hp : p ∈ Ioo (0:ℝ) 1) :
    sequenceLaw m w (ball m (ENNReal.ofReal (cutoff w p))) = ENNReal.ofReal p :=
  (ball_content _ _ _).trans (exact_energy h₀ hw hp)

end NonparametricBayes.AdaptiveCredibleBall

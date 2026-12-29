/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesWitness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scaling the dimension and coefficient tails
GV (2017), (10.27)–(10.31), pp. 291–292. The generic
dimension tail can have a leading constant in the exponent
smaller than one. This just reduces the diverging multiplier.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set
open scoped ENNReal Topology
namespace NonparametricBayes

def leakFactor (L D b : ℝ) := (min L 1*b-2)/D

theorem tendsto_leakFactor {ι : Type*} {l : Filter ι} {b : ι → ℝ}
    (hb : Tendsto b l atTop) {L D : ℝ} (hl : 0 < L) (hd : 0 < D) :
    Tendsto (fun i => leakFactor L D (b i)) l atTop := by
  have ht := hb.const_mul_atTop (lt_min hl zero_lt_one)
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (M*D+2))] with i hi
  exact (le_div_iff₀ hd).mpr (by linarith)

theorem leakFactor_cost_le {L D b t : ℝ} (hd : 0 < D)
    (hb : 0 ≤ b) (ht : 1 ≤ t) :
    leakFactor L D b * (D*t)+2 ≤ L*(b*t) ∧ leakFactor L D b * (D*t)+2 ≤ b*t := by
  have he : leakFactor L D b * (D*t) = (min L 1*b-2)*t := by
    rw [leakFactor,← mul_assoc,div_mul_cancel₀ _ hd.ne']
  rw [he]
  have h₀ := zero_le_one.trans ht
  have hm := mul_nonneg hb h₀
  constructor
  · linarith [mul_le_mul_of_nonneg_right (min_le_left L 1) hm]
  linarith [mul_le_mul_of_nonneg_right (min_le_right L 1) hm]

theorem layerDecay_antitone : Antitone layerDecay := fun _ _ h =>
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg h))

theorem series_coefficient_tail_le {j J : ℕ} {R u : ℝ}
    (hj : j ≤ J) (hJ : 0 < J) (hr : log J+u ≤ R) :
    (j:ℝ≥0∞)*layerDecay R ≤ layerDecay u := by
  refine (mul_le_mul' (Nat.cast_le.mpr hj) le_rfl).trans ?_
  rw [layerDecay,layerDecay,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
  apply ENNReal.ofReal_le_ofReal
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  rw [← exp_log hp,← exp_add,exp_le_exp]
  linarith

theorem dimensionTail_le_layerDecay {p : ℕ → ℝ≥0∞} {J : ℕ} {L D b t s : ℝ}
    (hl : 0 < L) (hd : 0 < D) (hb : 0 ≤ b) (ht : 1 ≤ t)
    (hj : b*t ≤ J*(log J)^s) (hp : dimensionTail p J ≤ layerDecay (L*J*(log J)^s)) :
    dimensionTail p J ≤ layerDecay (leakFactor L D b*(D*t)+2) := by
  refine hp.trans (layerDecay_antitone ((leakFactor_cost_le (L := L) hd hb ht).1.trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hj hl.le

end NonparametricBayes

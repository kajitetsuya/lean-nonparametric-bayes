/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.DyadicGrowth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Finding simultaneous good dilations
GV (2017), Theorem 12.17(iv), pp. 386–387 and Lemma K.8, p. 611. We derive the needed uniform bound from measurable slow variation without any monotonicity of the slowly varying factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def slowReal (S : ℝ → ℝ) := ∀ a : ℝ, 0 < a →
  Tendsto (fun x : ℝ => S (a*x)/S x) atTop (𝓝 1)

def bad (S : ℝ → ℝ) (x ε : ℝ) := {a | ε ≤ |S (a*x)/S x-1|} ∩ Icc (1:ℝ) 6

theorem tendsto_measure_volume_bad {S : ℝ → ℝ} (hm : Measurable S) (hs : slowReal S)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => volume (bad S (x n) ε)) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc (1:ℝ) 6)
  let f := fun n (a : ℝ) => S (a*x n)/S (x n)
  have h : TendstoInMeasure μ f atTop (fun _ => 1) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (show Measurable (f n) by unfold f;fun_prop).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact (hs a (lt_of_lt_of_le zero_lt_one ha.1)).comp hx
  refine (tendstoInMeasure_iff_norm.mp h ε he).congr fun n => ?_
  unfold μ f bad
  simp only [Real.norm_eq_abs]
  rw [Measure.restrict_apply (measurableSet_le measurable_const (by fun_prop))]

theorem exists_simultaneous_good {A B : Set ℝ} {u : ℝ} (hu : 1 ≤ u)
    (h : volume A + volume B < 1) : ∃ a ∈ Icc (1:ℝ) 2, a ∉ A ∧ u*a ∉ B := by
  have hp : 0 < u := by linarith
  by_contra! ht
  have hh : Icc (1:ℝ) 2 ⊆ A ∪ ((u * ·) ⁻¹' B) := by
    intro a ha
    exact or_iff_not_imp_left.mpr (ht a ha)
  have he := (measure_mono hh).trans (measure_union_le _ _ (μ := volume))
  rw [Real.volume_Icc,Real.volume_preimage_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp),
    show (2:ℝ)-1=1 by norm_num,ENNReal.ofReal_one] at he
  have hl : ENNReal.ofReal u⁻¹ ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hu)
  exact (not_lt_of_ge (he.trans (add_le_add le_rfl (mul_le_of_le_one_left bot_le hl)))) h

end NonparametricBayes.WhiteNoise

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CorrectedEndpoints

/-! # An efficient median and interval length
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 20–21. For the median the scale ratio can vary provided it remains bounded away from zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {I : Type*} {l : Filter I} {P : I → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {s a m c : I → ℝ} {v : ℝ≥0} {p : ℝ}

theorem shapeLimit.tendsto_median (h : shapeLimit l P s a m v)
    (hv : 0 < v) (hs : ∀ᶠ i in l, 0 < s i) {k : ℝ}
    (hk : 0 < k) (ha : ∀ᶠ i in l, k ≤ a i) :
    Tendsto (fun i => scaled (s i) (m i) (inverseCDF (P i) (1/2))) l (𝓝 0) := by
  have ht := h.tendsto_quantiles hv hs (ha.mono fun _ hi => hk.trans_le hi)
    (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  rw [inverseCDF_eq_zero hv] at ht
  have hu := (tendsto_zero_iff_norm_tendsto_zero.mp ht).div_const k
  rw [zero_div] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ha] with i hi
  rw [le_div_iff₀ hk,show scaled (s i*a i) (m i) (inverseCDF (P i) (1/2)) =
    scaled (s i) (m i) (inverseCDF (P i) (1/2))*a i by unfold scaled;ring,
    norm_mul,Real.norm_of_nonneg (hk.trans_le hi).le]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

theorem shapeLimit.tendsto_corrected_sub_corrected (h : shapeLimit l P s a m v)
    (hv : 0 < v) (hs : ∀ᶠ i in l, 0 < s i) (ha : ∀ᶠ i in l, 0 < a i)
    (hp : p ∈ Ioo (0:ℝ) 1) (c : I → ℝ) :
    Tendsto (fun i => s i*(corrected (P i) (a i) (c i) (1-p)-corrected (P i) (a i) (c i) p))
      l (𝓝 (2*inverseCDF (gaussianReal 0 v) (1-p))) := by
  have hq : 1-p ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  have ht := (h.tendsto_quantiles hv hs ha hq).sub (h.tendsto_quantiles hv hs ha hp)
  rw [show inverseCDF (gaussianReal 0 v) (1-p)-inverseCDF (gaussianReal 0 v) p =
    2*inverseCDF (gaussianReal 0 v) (1-p) by rw [inverseCDF_eq_neg_inverseCDF hv hp];ring] at ht
  exact ht.congr fun i => by unfold scaled corrected;ring

theorem power_scale_eq {n α : ℝ} (hn : 0 ≤ n) :
    √n * √α = √(n*α) := (sqrt_mul hn α).symm

end NonparametricBayes.FractionalPosterior

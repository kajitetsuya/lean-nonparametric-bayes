/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavyIntervals
public import NonparametricBayes.Series.PosteriorProjection

/-! # A deterministic split of sequence loss
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. The retained low coefficients
pay a fixed approximation error. High coefficients pay the truth
energy and a clipped squared moment, counted only for large draws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

def excessSquare (a g : ℝ) := (spill a g).indicator (fun f => ENNReal.ofReal (f^2))

theorem excess_measurable (a g : ℝ) : Measurable (excessSquare a g) :=
  (show Measurable (fun f : ℝ => ENNReal.ofReal (f^2)) by fun_prop).indicator
      (measurableSet_spill a g)

theorem excess_support {a g f : ℝ} {v : ℝ≥0∞} (h : v * excessSquare a g f ≠ 0) :
    f ∈ spill a g := by
  by_contra he
  rw [excessSquare,indicator_of_notMem he,mul_zero] at h
  exact h rfl

theorem square_charge_le {a : ℝ} (ha : 1 ≤ a) (g f : ℝ) :
    ENNReal.ofReal ((f-g)^2) ≤ ENNReal.ofReal (34*a^4*g^2) + 2*excessSquare a g f := by
  have he : g^2 ≤ a^4*g^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha)
  by_cases h : f ∈ spill a g
  · rw [excessSquare,indicator_of_mem h,← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f+g)])
  have hu : |f| ≤ 4*a^2*|g| := le_of_not_ge h
  have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow,sq_abs] at hb
  exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f+g)] :
    (f-g)^2 ≤ 34*a^4*g^2)) le_self_add

variable {I : Type*} {g f a r t : I → ℝ}

def baseCost (L : Set I) (a r t g : I → ℝ) (i : I) :=
  if i ∈ L then ENNReal.ofReal ((r i/|t i|)^2) else ENNReal.ofReal (34*(a i)^4*(g i)^2)

theorem square_split_le (L : Set I) (ha : ∀ i, 1 ≤ a i) (ht : ∀ i ∈ L, t i ≠ 0)
    (hf : ∀ i ∈ L, |t i*(f i-g i)| ≤ r i) :
    sequenceLoss g f ≤ (∑' i, baseCost L a r t g i) +
      2*(∑' i, if i ∈ L then 0 else excessSquare (a i) (g i) (f i)) := by
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ L
  · simp only [baseCost,ite_eq_left hi,mul_zero,add_zero]
    have he : |f i-g i| ≤ r i/|t i| := by
      rw [le_div_iff₀ (abs_pos.mpr (ht i hi)),mul_comm,← abs_mul]
      exact hf i hi
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    exact ENNReal.ofReal_le_ofReal hh
  simpa only [baseCost,ite_eq_right hi] using square_charge_le (ha i) (g i) (f i)

theorem one_le_excess_required (L : Set I) (ha : ∀ i, 1 ≤ a i) (ht : ∀ i ∈ L, t i ≠ 0)
    (hf : ∀ i ∈ L, |t i*(f i-g i)| ≤ r i) {v : ℝ≥0∞} (hv : v ≠ 0) (hu : v ≠ ∞)
    (h : (∑' i, baseCost L a r t g i) + 2*v < sequenceLoss g f) :
    1 ≤ ∑' i, if i ∈ L then 0 else v⁻¹ * excessSquare (a i) (g i) (f i) := by
  have he : v ≤ ∑' i, if i ∈ L then 0 else excessSquare (a i) (g i) (f i) := by
    by_contra! hh
    exact (not_le_of_gt h) ((square_split_le L ha ht hf).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl hh.le)))
  refine (ENNReal.inv_mul_cancel hv hu).symm.le.trans ((mul_le_mul' le_rfl he).trans_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => by split <;> simp

end NonparametricBayes.HeavyTailedSeries

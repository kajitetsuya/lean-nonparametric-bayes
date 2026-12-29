/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.PosteriorSlices

/-! # Integration on arbitrary increasing loss scales
Han, arXiv:1704.07513v3, Theorem 2.3 and (A.3), PDF pp. 8, 23–24. The levels need
only be cofinal in the attained losses. The estimate charges the
next level at the probability of missing the current level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {R : Kernel X Θ} [IsMarkovKernel R]
    {D : Θ → ℝ} {a : ℕ → ℝ}

omit [MeasurableSpace Θ] in
theorem count_levels_le (h : ∀ θ, ∃ k, D θ ≤ a k) (θ : Θ) :
    ENNReal.ofReal (D θ) ≤ ENNReal.ofReal (a 0) +
      ∑' k, ENNReal.ofReal (a (k+1))*{z | a k < D z}.indicator (1 : Θ → ℝ≥0∞) θ := by
  let j := Nat.find (h θ)
  have he : D θ ≤ a j := Nat.find_spec (h θ)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  cases hj : j with
  | zero => exact le_self_add
  | succ k =>
    have hl : a k < D θ := lt_of_not_ge (Nat.find_min (h θ) (show k < j by omega))
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (le_tsum (f := fun i =>
      ENNReal.ofReal (a (i+1))*{z | a i < D z}.indicator (1 : Θ → ℝ≥0∞) θ) k)
    rw [indicator_of_mem (show θ ∈ {z | a k < D z} from hl),Pi.one_apply,mul_one]

theorem posterior_levels_le (h : ∀ θ, ∃ k, D θ ≤ a k) (hd : Measurable D)
    {v : ℕ → ℝ≥0∞} (hv : ∀ k, (∫⁻ x, R x {θ | a k < D θ} ∂P) ≤ v k) :
    (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (D θ) ∂R x ∂P) ≤
    ENNReal.ofReal (a 0) + ∑' k, ENNReal.ofReal (a (k+1))*v k := by
  let A := fun k => {θ | a k < D θ}
  have hm (k) : MeasurableSet (A k) := measurableSet_lt measurable_const hd
  have ht (k) : Measurable (fun θ => ENNReal.ofReal (a (k+1)) *
      (A k).indicator (1 : Θ → ℝ≥0∞) θ) := measurable_const.mul (measurable_const.indicator (hm k))
  have he (x : X) : (∫⁻ θ, ENNReal.ofReal (D θ) ∂R x) ≤
      ENNReal.ofReal (a 0) + ∑' k, ENNReal.ofReal (a (k+1))*R x (A k) := by
    refine (lintegral_mono (count_levels_le h)).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_tsum (fun k => (ht k).aemeasurable)]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator_one (hm _)]
  refine (lintegral_mono he).trans ?_
  have hp (k) : Measurable (fun x => ENNReal.ofReal (a (k+1))*R x (A k)) :=
    measurable_const.mul (R.measurable_coe (hm _))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun k => (hp k).aemeasurable)]
  refine add_le_add le_rfl (tsum_le_tsum fun k => ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (hv _)

def profileCost (γ : ℝ) :=
  ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^γ)*layerDecay ((k:ℝ)+1)

theorem profileCost_lt_top (γ : ℝ) : profileCost γ < ∞ := by
  have h := ((summable_pow_mul_exp_neg_nat_mul ⌈γ⌉₊ (by norm_num : (0:ℝ) < 1)).comp_injective
    (show Function.Injective (fun k : ℕ => k+2) from fun _ _ h => Nat.add_right_cancel h)).mul_right (exp 1)
  refine lt_of_le_of_lt (tsum_le_tsum ?_) h.tsum_ofReal_lt_top
  intro k
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,layerDecay]
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add,
    show -(1:ℝ)*(k+2)+1 = -(k+1:ℝ) by ring]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  simpa only [rpow_natCast] using
    rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      1 ≤ (k:ℝ)+2) (Nat.le_ceil γ)

end NonparametricBayes

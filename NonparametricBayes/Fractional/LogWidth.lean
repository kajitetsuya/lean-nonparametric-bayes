/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PrefixCost

/-! # The summed log price of a polynomial window
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 1, PDF p. 6. Individually the narrowest windows have
logarithmic cost, but the total cost of the widths is linear in
the number of retained coordinates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries

theorem log_width_sum_le (J : ℕ) (hj : 0 < J) :
    (∑ i ∈ Finset.range J, log ((J:ℝ)/freq i)) ≤ J := by
  let U : ℕ → ℝ := fun i => i*log ((J:ℝ)/i)
  have hp : 0 < (J:ℝ) := by positivity
  have he (i : ℕ) : log ((J:ℝ)/freq i) ≤ 1+(U (i+1)-U i) := by
    by_cases hi : i = 0
    · subst i; simp [freq,U]
    have hx : 0 < (i:ℝ) := by positivity
    have hy : 0 < (i:ℝ)+1 := by positivity
    have hu := log_le_sub_one_of_pos (by positivity : 0 < ((i:ℝ)+1)/i)
    rw [log_div hy.ne' hx.ne'] at hu
    have hh := mul_le_mul_of_nonneg_left hu hx.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at hh
    unfold U freq
    rw [Nat.cast_add,Nat.cast_one,log_div hp.ne' hy.ne', log_div hp.ne' hx.ne']
    linarith
  refine (Finset.sum_le_sum (s := Finset.range J) (fun i _ => he i)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp [U,div_self hp.ne']

def width (α J k : ℝ) := (k/J)^(1/2+α)

theorem width_eq_exp {α J k : ℝ} (hk : 0 < k) (hj : 0 < J) :
    width α J k = exp (-((1/2+α)*log (J/k))) := by
  rw [width,rpow_def_of_pos (by positivity),log_div hk.ne' hj.ne',log_div hj.ne' hk.ne']
  congr 1
  ring

theorem powerScale_mul_width_eq_powerScale {α J k : ℝ} (hk : 0 < k) (hj : 0 < J) :
    powerScale α k * width α J k = powerScale α J := by
  rw [width,div_rpow hk.le hj.le,powerScale,powerScale,rpow_neg hk.le,rpow_neg hj.le,
    ← mul_div_assoc,inv_mul_cancel₀ (by positivity),one_div]

def LowerDensity (H : Measure ℝ) (C p : ℝ) :=
  ∀ (x w B : ℝ), 0 < w → |x|+w ≤ B → e (-(C*(1+B^p))) * ENNReal.ofReal w ≤ H (Icc x (x+w))

theorem lowerDensity_abs_log_add {H : Measure ℝ} {h : ℝ → ℝ} {c d p : ℝ}
    (hh : H = volume.withDensity fun x => ENNReal.ofReal (h x))
    (hc : 0 < c) (hd : 0 ≤ d) (hp : 0 < p)
    (hl : ∀ x, c*exp (-(d*|x|^p)) ≤ h x) :
    LowerDensity H (|log c|+d) p := by
  intro x w B hw hb
  rw [hh,withDensity_apply _ measurableSet_Icc,
    ← show volume (Icc x (x+w)) = ENNReal.ofReal w by rw [Real.volume_Icc,add_sub_cancel_left],
    ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun y hy =>
    ENNReal.ofReal_le_ofReal (le_trans ?_ (hl y))
  have he : |y| ≤ B := by
    rw [abs_le];constructor <;> linarith [hy.1,hy.2,le_abs_self x,neg_le_abs x]
  have hx : 0 ≤ B := (abs_nonneg _).trans he
  have ht : c*exp (-(d*|y|^p)) = exp (log c + -(d*|y|^p)) := by rw [exp_add,exp_log hc]
  rw [ht,exp_le_exp]
  linarith [neg_le_abs (log c),mul_nonneg (abs_nonneg (log c)) (rpow_nonneg hx p),
    mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) he hp.le) hd]

end NonparametricBayes.TemperedPosterior

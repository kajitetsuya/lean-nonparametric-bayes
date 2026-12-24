/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerMoments
public import NonparametricBayes.Fractional.PrefixCost

/-! # Small intervals and tails with a different power at every coordinate
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 3, (14), and (16), PDF pp. 7–8. The uniform
comparison is made after multiplication by the coefficient scale.
The first few powers may be arbitrarily small positive numbers.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries

def relativeScale (b σ k : ℝ) := powerScale b k/σ

def penalty (b σ k p : ℝ) := (relativeScale b σ k)^p/p

variable {b σ k p L n : ℝ}

theorem relative_pos (hs : 0 < σ) (hk : 0 < k) (b : ℝ) : 0 < relativeScale b σ k :=
  div_pos (rpow_pos_of_pos hk _) hs

theorem penalty_pos (hs : 0 < σ) (hk : 0 < k) (hp : 0 < p) (b : ℝ) :
    0 < penalty b σ k p := div_pos (rpow_pos_of_pos (relative_pos hs hk _) _) hp

theorem scaled_variance (hk : 0 < k) (hs : 0 < σ) (hp : 0 < p)
    (hr : 8 ≤ relativeScale b σ k ^ p) :
    σ^2*(64:ℝ)^(1/p) ≤ k^(-(2*b)-1) := by
  have hx := relative_pos hs hk b
  have hu : (64:ℝ)^(1/p) ≤ (relativeScale b σ k)^2 := by
    have hh : (64:ℝ) ≤ (relativeScale b σ k ^ p)^2 := by nlinarith
    have he := rpow_le_rpow (by norm_num) hh (by positivity : 0 ≤ 1/p)
    rw [← rpow_natCast_mul (by positivity),← rpow_mul hx.le,
      show p*((↑(2:ℕ):ℝ)*(1/p)) = 2 by push_cast;field_simp,rpow_two] at he
    exact he
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg σ)).trans_eq ?_
  rw [← mul_pow,relativeScale,mul_div_cancel₀ _ hs.ne',powerScale,← rpow_mul_natCast hk.le]
  congr 1
  push_cast
  ring

def intervalPrice (L p n σ z : ℝ) :=
  log 4 + (1/p)*log 8 + log (√n) + log σ + (L+1)*z

theorem variable_interval (hp : 0 < p) (hu : p ≤ 1) (hs : 0 < σ) (hk : 0 < k)
    (hn : 0 < n) (hl : 1 ≤ L) {g : ℝ} (hg : |g| ≤ L*powerScale b k)
    (hw : 1/√n ≤ powerScale b k) :
    let w := 1/(√n*σ)
    e (-intervalPrice L p n σ (penalty b σ k p)) ≤ law p (Icc (g/σ) (g/σ+w)) := by
  intro w
  have hx := relative_pos hs hk b
  have hp' := zero_lt_one.trans_le hl
  have hw' : w ≤ relativeScale b σ k := by
    unfold w relativeScale
    rw [← div_div]
    exact div_le_div_of_nonneg_right hw hs.le
  have he : |g/σ|+w ≤ (L+1)*relativeScale b σ k := by
    rw [abs_div,abs_of_pos hs,add_mul,one_mul]
    exact add_le_add ((div_le_div_of_nonneg_right hg hs.le).trans_eq (mul_div_assoc _ _ _)) hw'
  have hi : e (-intervalPrice L p n σ (penalty b σ k p)) =
      ENNReal.ofReal (1/(4*(8:ℝ)^(1/p))) * e (-((L+1)*penalty b σ k p))*ENNReal.ofReal w := by
    unfold intervalPrice w e
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    have ht : log 4 + 1/p*log 8 = log (4*(8:ℝ)^(1/p)) := by
      rw [log_mul (by norm_num) (by positivity),log_rpow (by norm_num)]
    rw [ht,add_assoc _ (log (√n)) (log σ),← log_mul (by positivity : √n ≠ 0) hs.ne',
      neg_add,neg_add,exp_add,exp_add,exp_neg,exp_log (by positivity),exp_neg,
      exp_log (by positivity)]
    ring_nf
  rw [hi,law,withDensity_apply _ measurableSet_Icc,
    ← show volume (Icc (g/σ) (g/σ+w)) = ENNReal.ofReal w by rw [Real.volume_Icc,add_sub_cancel_left],
    ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun z hz => mul_le_mul' (law_center hp hu) ?_
  have hh : |z| ≤ (L+1)*relativeScale b σ k := by
    rw [abs_le]
    have h₀ : 0 < w := by unfold w;positivity
    constructor <;> linarith [hz.1,hz.2,le_abs_self (g/σ),neg_le_abs (g/σ)]
  have hd := rpow_le_rpow (abs_nonneg _) hh hp.le
  rw [mul_rpow (by positivity) hx.le] at hd
  have hm : (L+1)^p ≤ L+1 := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L+1) hu
  unfold shape
  refine e_mono (neg_le_neg ?_)
  rw [penalty,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_right hm (by positivity))) hp.le

end NonparametricBayes.TemperedPosterior

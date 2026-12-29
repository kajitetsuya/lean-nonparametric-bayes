/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SignalTail

/-! # The local price at arbitrary log powers
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. A log-density exponent p and
a negative log-scale exponent d give prediction error of order
(log n)^(pd/2). This keeps the logarithmic factor inside the
optimal bias-variance balance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def noiseRadius (x : ℝ) := √(5*log x/2)

def sharpConstant (C p D : ℝ) := 8*(8+C*(1+(D+1)^p))

def sharpRadius (C p D d n : ℝ) := √(sharpConstant C p D * (log n)^(d*p))

variable {C p D d L G g s t n : ℝ}

theorem noiseRadius_sq (hn : 1 ≤ n) : noiseRadius n ^ 2 = 5*log n/2 :=
  sq_sqrt (by have h := log_nonneg hn; positivity)

theorem sharp_price (hc : 0 ≤ C) (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d)
    (hl : 1 ≤ log n) (hn : 1 ≤ n) :
    2*noiseRadius n ≤ sharpRadius C p D d n ∧
    (noiseRadius n+1)^2/2 +
      (logPrice C p (exp ((D+1)*(log n)^d)-1)+log n)+2*log n ≤
      sharpRadius C p D d n ^ 2/8 := by
  have hz : 0 < log n := by linarith
  have h : log n ≤ (log n)^(d*p) := by
    simpa using rpow_le_rpow_of_exponent_le hl (one_le_mul_of_one_le_of_one_le hd hp)
  have he : 1 ≤ (log n)^(d*p) := hl.trans h
  have hk := noiseRadius_sq hn
  have hi : sharpRadius C p D d n ^ 2 = sharpConstant C p D * (log n)^(d*p) :=
    sq_sqrt (by unfold sharpConstant;positivity)
  have hw : 0 ≤ C*(1+(D+1)^p) := by positivity
  constructor
  · have hu : 0 ≤ sharpRadius C p D d n := sqrt_nonneg _
    unfold sharpConstant at hi
    nlinarith [mul_nonneg hw (by positivity : 0 ≤ (log n)^(d*p))]
  rw [hi,logPrice,show 1+(exp ((D+1)*(log n)^d)-1) = exp ((D+1)*(log n)^d) by ring,log_exp,
    mul_rpow (by positivity) (by positivity),← rpow_mul hz.le,sharpConstant]
  nlinarith [sq_nonneg (noiseRadius n-1),mul_le_mul_of_nonneg_left he hc]

theorem sharp_center_le (hD : 0 ≤ D) (hl : 1 ≤ L) (hd : 1 ≤ d)
    (hg : |g| ≤ G) (hm : G+2 ≤ L) (hs : exp (-(D*L^d)) ≤ |s|) :
    |g/s|+exp (-L) ≤ exp ((D+1)*L^d)-1 := by
  have hz : 0 < L := by linarith
  have hv := (exp_pos _).trans_le hs
  have hh : |g/s| ≤ G * exp (D*L^d) := by
    rw [abs_div,div_le_iff₀ hv]
    refine hg.trans ?_
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg ((abs_nonneg _).trans hg) (exp_pos (D*L^d)).le)
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at h
    exact h
  have hu : L ≤ L^d := by simpa using rpow_le_rpow_of_exponent_le hl hd
  have hb : G+2 ≤ exp (L^d) := by linarith [add_one_le_exp (L^d)]
  have ha : 1 ≤ exp (D*L^d) := one_le_exp_iff.mpr (by positivity)
  rw [add_mul,one_mul,exp_add]
  nlinarith [exp_le_one_iff.mpr (by linarith : -L ≤ 0),
    mul_le_mul_of_nonneg_right hb (exp_pos (D*L^d)).le]

theorem sharp_resolves {H : Measure ℝ} (hf : IntervalFloor H C p)
    (hc : 0 ≤ C) (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d)
    (hn : 1 ≤ n) (hl : 1 ≤ log n) (hg : |g|+2 ≤ log n)
    (hs : exp (-(D*(log n)^d)) ≤ |s|) (ht : |t*s| ≤ n) :
    Resolves H t s g (noiseRadius n) (sharpRadius C p D d n) (2*log n) := by
  obtain ⟨hr,he⟩ := sharp_price hc hp hD hd hl hn
  refine hf.resolves (abs_pos.mp ((exp_pos _).trans_le hs))
    (sharp_center_le hD hl hd le_rfl hg hs) ?_ hr he
  have hx : 0 < n := by linarith
  rw [exp_neg,exp_log hx,← div_eq_mul_inv]
  exact (div_le_one hx).mpr ht

end NonparametricBayes.HeavyTailedSeries

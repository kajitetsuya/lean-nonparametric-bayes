/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SignalIdentity

/-! # Deterministic bias charge on the low frequencies
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The score ignores the first coordinate, so the hypothesis at frequency one is explicit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t : Seq} {n a p B : ℝ}

theorem freq_power_log_le {x N d : ℝ} (hx : 2 ≤ x) (hn : x ≤ N) (hd : 1 ≤ d) :
    x^d*log N ≤ 3*N^d*log x := by
  have hp : 0 < x := by linarith
  have hq := hp.trans_le hn
  have hl := log_nonneg (show 1 ≤ x by linarith)
  calc
    _ = x^(d-1)*(x*log N) := by rw [← mul_assoc,← rpow_add_one hp.ne',sub_add_cancel]
    _ ≤ N^(d-1)*(3*N*log x) := mul_le_mul
      (rpow_le_rpow hp.le hn (by linarith)) (freq_log_le hx hn)
      (mul_nonneg hp.le (log_nonneg (by linarith))) (by positivity)
    _ = _ := by rw [rpow_sub_one hq.ne'];field_simp

theorem precision_sq_le (h : mild k p B) (a : ℝ) (i : ℕ) :
    precision k a i ^ 2 ≤ B^2 * freq i^(1+2*a) * freq i^(degree a p+2*p) := by
  have hp := zero_lt_one.trans_le (freq_ge i)
  rw [precision,div_eq_mul_inv]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (h.inverse i).2 (show 0 ≤ freq i^(1+2*a) by positivity)) 2).trans_eq ?_
  have he : freq i^(degree a p+2*p) = freq i^(1+2*a)*(freq i^(2*p))^2 := by
    rw [← rpow_mul_natCast hp.le,← rpow_add hp]
    congr 1
    unfold degree;push_cast;ring
  rw [he]
  ring

theorem head_ratio_le (h : mild k p B) (ha : 0 ≤ a) (hn : 0 < n) {i : ℕ}
    (hx : 2 ≤ freq i) (hi : freq i ≤ effective a p n) :
    (precision k a i/n)^2 * (effective a p n*log (effective a p n)) ≤
      3*B^2*rateSq a p n * (log (freq i)*freq i^(1+2*a)) := by
  let N := effective a p n
  let x := freq i
  have hp : 0 < N := by unfold N effective;positivity
  have hq : 0 < x := by unfold x;linarith
  have hl : 0 ≤ log N := log_nonneg (by unfold N;linarith)
  have hu :=
      freq_power_log_le hx hi (show 1 ≤ degree a p + 2*p by linarith [one_le_degree ha h.1,h.1])
  change (precision k a i/n)^2*(N*log N) ≤ 3*B^2*(N^(1+2*p)/n)*(log x*x^(1+2*a))
  have he : N*N^(degree a p+2*p) = N^(1+2*p)*n := by
    rw [rpow_add hp,effective_rpow_eq ha h.1 hn,rpow_add hp,rpow_one]
    ring
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (B^2*x^(1+2*a)*x^(degree a p+2*p))*(N*log N) :=
      mul_le_mul_of_nonneg_right (precision_sq_le h a i) (by positivity)
    _ = B^2*x^(1+2*a)*N*(x^(degree a p+2*p)*log N) := by ring
    _ ≤ B^2*x^(1+2*a)*N*(3*N^(degree a p+2*p)*log x) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 3*B^2*(N*N^(degree a p+2*p))*(log x*x^(1+2*a)) := by ring
    _ = _ := by rw [he];field_simp

theorem bias_charge_le (h : mild k p B) (ha : 0 ≤ a) (hn : 0 < n) (ht : t 0 = 0)
    {i : ℕ} (hi : freq i ≤ effective a p n) :
    bias k t n a i^2*(effective a p n*log (effective a p n)) ≤
      3*B^2*rateSq a p n * info k t n a i := by
  by_cases hz : i = 0
  · simp [hz,bias,info,signal,ht]
  have hx : 2 ≤ freq i := by unfold freq;exact_mod_cast (show 2 ≤ i+1 by omega)
  rw [bias_eq h hn,info_eq h hn]
  linarith only [mul_le_mul_of_nonneg_right (head_ratio_le h ha hn hx hi)
    (sq_nonneg (multiplier k n a i*t i))]

end NonparametricBayes.AdaptiveCredibleBall

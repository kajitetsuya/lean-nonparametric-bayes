/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpeedBound

/-! # Integrated variance scale of the normalized coefficient paths
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. A common finite-prefix bound for both the anchored sum and the derivative.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries Finset
variable {k : Seq} {n a p B A : ℝ}

def budget (B n : ℝ) := 64*price B*logScale n^6

theorem budget_nonneg (B n : ℝ) : 0 ≤ budget B n := by unfold budget price;positivity

theorem major_sum_le (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a) (m : ℕ) :
    ∑ i ∈ range m, major k n p a i^2 ≤ budget B n / effective a p n := by
  let N := effective a p n
  have ⟨hl,hu⟩ := dimension_range_bounds ha h.1 hn
  have hp : 0 < N := zero_lt_one.trans_le hl
  have he (i : ℕ) : major k n p a i^2 = (4*logScale n)^2/N^2 *
      (logScale (freq i)^4 * multiplier k n a i^2) := by
    change (4*logScale n*logScale (freq i)^2*multiplier k n a i/N)^2 = _
    rw [div_pow];ring
  simp_rw [he]
  rw [← mul_sum]
  have hh := sum_price_le h hn ha m (by decide : 4 ≤ 4)
  have hs : price B*logScale N^4*(4*N) ≤ price B*logScale n^4*(4*N) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_logScale hl)) (logScale_mono hp hu) 4)
      (by unfold price;positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans hs) (by positivity :
    0 ≤ (4*logScale n)^2/N^2)).trans_eq ?_
  change _ = budget B n/N
  unfold budget
  field_simp
  ring

theorem sum_le (h : mild k p B) (hn : 1 ≤ n) (ha : a ∈ Icc (0:ℝ) A)
    {w : Seq} (hw : ∀ i, |w i| ≤ major k n p a i) (m : ℕ) :
    ∑ i ∈ range m, w i^2 ≤ budget B n/effective A p n := by
  have he := zero_lt_one.trans_le (dimension_range_bounds (ha.1.trans ha.2) h.1 hn).1
  refine le_trans ?_ ((major_sum_le h hn ha.1 m).trans
    (div_le_div_of_nonneg_left (budget_nonneg _ _) he (dimension_anti ha.1 h.1 hn ha.2)))
  refine sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapPrefix

/-! # Forcing empirical Bayes to oversmooth
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The upper endpoint may depend on the precision but must allow the required excess smoothness. The noise event only uses the initial bounded part of the search.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t z : Seq} {β p a n B M ρ A : ℝ}

theorem infoSum_le_chargePrice (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ht : rectangle β M t) (hm : 0 ≤ M) (hg : gap t ρ (effective β p n))
    (hr : 1 ≤ ρ) (hT : 1 < effective β p n) (he : ρ^2 ≤ effective β p n)
    (ha : β ≤ a) (ha' : a ≤ liftBy β ρ (effective β p n))
    (hl : 1 ≤ log (effective a p n)) (m : ℕ) :
    infoSum k t n a m ≤ M*chargePrice B*effective a p n*log (effective a p n) := by
  have hx := (dimension_range_bounds (hb.le.trans ha) h.1 hn).1
  have hq := zero_lt_one.trans_le hx
  have hp := zero_lt_one.trans hT
  have h₀ := ha'.trans (lift_bounds hr hT he β).2
  obtain ⟨hu,hv⟩ := gap_le hn hb h.1 ha h₀
  have hw := head_factor_le hT hq hr ha' hu
  have hh := Finset.sum_le_sum (s := Finset.range m) fun i _ =>
    info_le_headCap h hn hb ht hm ha hg i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have ht' := deterministic_le h hn hb.le m
    (hl.trans (log_le_log hq (dimension_anti hb.le h.1 hn ha)))
  exact hh.trans ((add_le_add (sum_range_le_effective hm hn hb h.1 hr a m)
    (mul_le_mul_of_nonneg_left ht' (by positivity))).trans
      (gap_scalar_le hm (show 0 ≤ price B by unfold price;positivity)
        (by positivity) hT.le hx hv hu hw))

theorem price_le_chargePrice (hB : 1 ≤ B) : 8*price B ≤ chargePrice B := by
  have hh : 8 ≤ (1+B)^2*16 := by nlinarith
  unfold chargePrice
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ price B by unfold price;positivity)]

theorem exists_chargePrice_le_tolerance_div (hB : 1 ≤ B) : ∃ M : ℝ, 0 < M ∧ M*chargePrice B ≤
    tolerance B/4 := by
  have hp : 0 < chargePrice B := by unfold chargePrice price;positivity
  have ht := tolerance_pos hB
  exact ⟨tolerance B/4/chargePrice B,by positivity,le_of_eq (div_mul_cancel₀ _ hp.ne')⟩

theorem liftBy_le (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ht : rectangle β M t) (hm : 0 ≤ M) (hc : M*chargePrice B ≤ tolerance B/4)
    (hg : gap t ρ (effective β p n)) (hr : 1 ≤ ρ) (he : ρ^2 ≤ effective β p n)
    (hd : 4 ≤ effective (β+1/8) p n) (hl : 1 ≤ log (effective (β+1/8) p n))
    (hA : liftBy β ρ (effective β p n) ≤ A)
    (hz : z ∈ goodScore k t n p B (liftBy β ρ (effective β p n)))
    (hmax : maximizes k n A (readings k t n z) a) :
    liftBy β ρ (effective β p n) ≤ a := by
  have hT : 1 < effective β p n := lt_of_lt_of_le (by norm_num : (1:ℝ) < 4)
    (hd.trans (dimension_anti hb.le h.1 hn (by linarith)))
  obtain ⟨hu,hv⟩ := lift_bounds hr hT he β
  have hp (x : ℝ) (hx : x ∈ Ioo 0 (liftBy β ρ (effective β p n))) :
      4 ≤ effective x p n ∧ 1 ≤ log (effective x p n) := by
    have hs := dimension_anti hx.1.le h.1 hn (hx.2.le.trans hv)
    exact ⟨hd.trans hs,hl.trans (log_le_log (by linarith) hs)⟩
  refine forced_smoothness_le h hn hz hmax ⟨hb.le.trans hu,hA⟩ hp ?_
  intro x hx m
  obtain ⟨h₁,h₂⟩ := hp x hx
  have hh : infoSum k t n x m ≤ M*chargePrice B*effective x p n*log (effective x p n) := by
    rcases le_total β x with ha|ha
    · exact infoSum_le_chargePrice h hn hb ht hm hg hr hT he ha hx.2.le h₂ m
    refine (infoSum_le_price h hn ht hm ⟨hx.1.le,ha⟩ h₂ m).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (price_le_chargePrice h.2.1) hm) (by linarith)) (by linarith)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by linarith)) (by linarith))

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GapCost

/-! # Summing the two signal charges across the gap
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The cutoff shift is chosen so the squared excess power of the truth dimension is at most the gap factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t : Seq} {β p a n B M ρ : ℝ}

theorem sum_range_le_effective (hm : 0 ≤ M) (hn : 1 ≤ n) (hb : 0 < β) (hp : 0 ≤ p)
    (hr : 1 ≤ ρ) (a : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, headCap M β p n ρ a i ≤
      effective β p n/ρ*(M*effective β p n^(2*(a-β))*log (effective β p n)) := by
  let T := effective β p n
  let J := ⌊T/ρ⌋₊
  have hT : 1 ≤ T := (dimension_range_bounds hb.le hp hn).1
  have hx := zero_lt_one.trans_le hT
  have hl := log_nonneg hT
  have hv := zero_lt_one.trans_le hr
  have hc : (((Finset.range m).filter fun i => i < J).card:ℝ) ≤ T/ρ := by
    have he : ((Finset.range m).filter fun i => i < J).card ≤ J := by
      simpa using Finset.card_le_card (show (Finset.range m).filter (fun i => i < J)
        ⊆ Finset.range J from fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))
  unfold headCap
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hl)

theorem head_factor_le {T N : ℝ} (hT : 1 < T) (hN : 0 < N) (hr : 1 ≤ ρ)
    (ha : a ≤ liftBy β ρ T) (he : T ≤ N*T^(2*(a-β))) :
    T/ρ*T^(2*(a-β)) ≤ N := by
  have hp := zero_lt_one.trans hT
  have hv := zero_lt_one.trans_le hr
  have ht := (rpow_le_rpow_of_exponent_le hT.le (show 2*(a-β) ≤ 2*(liftBy β ρ T-β)
    by linarith)).trans_eq (lift_power_eq hr hT β)
  rw [div_mul_eq_mul_div,div_le_iff₀ hv]
  have hx := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_sqrt hv.le] at hx
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
    (by rw [mul_assoc,← sq];exact mul_le_mul_of_nonneg_left hx hN.le)

def chargePrice (B : ℝ) := 2+(1+B)^2*16*price B

theorem gap_scalar_le {T N R D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hR : 0 < R) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hl : log T ≤ 2*log N) (he : T ≤ N*R) (hc : T/ρ*R ≤ N) :
    T/ρ*(M*R*log T) + M*(1+B)^2/R*(8*D*T*log T) ≤
      M*(2+(1+B)^2*16*D)*N*log N := by
  have hq := zero_lt_one.trans_le hN
  have h₁ := (mul_le_mul hc hl (log_nonneg hT) hq.le)
  have h₂ := mul_le_mul ((div_le_iff₀ hR).mpr he) hl (log_nonneg hT) hq.le
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hM,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 8*M*(1+B)^2*D by positivity)]

end NonparametricBayes.AdaptiveCredibleBall

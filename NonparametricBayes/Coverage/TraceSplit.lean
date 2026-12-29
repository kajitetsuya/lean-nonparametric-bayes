/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.VarianceProfile

/-! # Uniform trace estimates with a real effective dimension
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8 and proof pp. 31–33. Rounding the split up avoids an exponential penalty at large smoothness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {N a H M : ℝ} {f : Seq}

theorem power_tail_le {J : ℕ} (hj : 0 < J) (ha : 0 < a) :
    ∑' i : ℕ, (prior a (J+i):ℝ) ≤ (J:ℝ)^(-2*a)/(2*a) := by
  have h := (summable_prior ha).comp_injective (show Function.Injective (fun i => J+i) from
    fun _ _ h => Nat.add_left_cancel h)
  refine le_of_tendsto' h.hasSum.tendsto_sum_nat fun m => ?_
  let g := fun i : ℕ => ((J+i:ℕ):ℝ)^(-(2*a))/(2*a)
  have hu (i : ℕ) : (prior a (J+i):ℝ) ≤ g i-g (i+1) := by
    have hx := next_power_le (show 0 < ((J+i:ℕ):ℝ) by positivity)
      (show 0 < 2*a by positivity)
    unfold g
    rw [prior_coe,freq,show -(1+2*a) = -(2*a)-1 by ring,← Nat.add_assoc J i 1,
      Nat.cast_add (J+i) 1,Nat.cast_one]
    exact hx
  have he := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hu i)
  rw [Finset.sum_range_sub'] at he
  exact (he.trans (sub_le_self _ (by unfold g;positivity : 0 ≤ g m))).trans_eq
    (by simp [g,neg_mul])

theorem tsum_le (hN : 1 ≤ N) (ha : 0 < a) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hs : Summable f)
    (hh : ∀ i, freq i ≤ N → f i ≤ H*N^(-2*a)/N)
    (ht : ∀ i, N ≤ freq i → f i ≤ M*(prior a i:ℝ)) :
    ∑' i, f i ≤ (2*(H+M)+M/(2*a))*N^(-2*a) := by
  let J := ⌈N⌉₊
  have hp := zero_lt_one.trans_le hN
  have hj : 0 < J := Nat.ceil_pos.mpr hp
  have hu : N ≤ (J:ℝ) := Nat.le_ceil N
  have hx : (J:ℝ) ≤ 2*N := by linarith [show (J:ℝ) < N+1 from Nat.ceil_lt_add_one hp.le]
  have hl : (∑ i ∈ Finset.range J, f i) ≤ 2*(H+M)*N^(-2*a) := by
    have h (i : ℕ) : f i ≤ (H+M)*N^(-2*a)/N := by
      rcases le_total (freq i) N with hi|hi
      · exact (hh i hi).trans (by gcongr;linarith)
      have he : (prior a i:ℝ) ≤ N^(-2*a)/N := by
        rw [prior_coe,← rpow_sub_one hp.ne',show -2*a-1 = -(1+2*a) by ring]
        exact rpow_le_rpow_of_nonpos hp hi (by linarith)
      refine (ht i hi).trans ((mul_le_mul_of_nonneg_left he hM).trans ?_)
      rw [← mul_div_assoc]
      gcongr;linarith
    have hb := Finset.sum_le_sum (s := Finset.range J) (fun i _ => h i)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hb
    exact (hb.trans (mul_le_mul_of_nonneg_right hx (by positivity))).trans_eq (by field_simp)
  have hr : (∑' i, f (J+i)) ≤ M/(2*a)*N^(-2*a) := by
    have hf := (summable_prior ha).comp_injective (show Function.Injective (fun i => J+i) from
      fun _ _ h => Nat.add_left_cancel h)
    have h₁ := (hs.comp_injective (show Function.Injective (fun i => J+i) from
      fun _ _ h => Nat.add_left_cancel h)).tsum_le_tsum
      (fun i => ht (J+i) (hu.trans (by unfold freq;push_cast;linarith [Nat.cast_nonneg (α := ℝ) i])))
      (hf.mul_left M)
    simp only [tsum_mul_left] at h₁
    have he := rpow_le_rpow_of_nonpos hp hu (by linarith : -2*a ≤ 0)
    refine h₁.trans ((mul_le_mul_of_nonneg_left ((power_tail_le hj ha).trans
      (div_le_div_of_nonneg_right he (by positivity))) hM).trans_eq (by ring))
  rw [← hs.sum_add_tsum_nat_add J,add_mul]
  simpa only [add_comm J] using add_le_add hl hr

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.InverseVariance

/-! # Head amplification and total squared cost
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. The cutoff contributes at most
one extra factor two to the low frequency count.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {β ν c C R : ℝ} {n : ℕ} {κ : ℕ → ℝ}

theorem sq_abs_sensitivity_le (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n)
    (op : Diagonal freq κ ν c C) (hr : 0 ≤ R) (i : ℕ) (hi : i < cutoff β ν n) :
    (R / |sensitivity κ n i|)^2 ≤
      (R * ((2:ℝ)^ν/c) * baseRate β ν n)^2 / effective β ν n := by
  let x := effective β ν n
  have hx : 0 < x := by unfold x effective;positivity
  have hf := zero_lt_one.trans_le (freq_ge i)
  have hc := op.1.1
  have ht : 0 < |sensitivity κ n i| := abs_pos.mpr (op.sensitivity_ne_zero freq_ge hn i)
  have h : c/(2*x)^ν ≤ |κ i| := by
    refine le_trans ?_ (op.2 i).1
    rw [rpow_neg hf.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (rpow_le_rpow hf.le (cut_low_le hb hv hn hi).2 hv)
  rw [mul_rpow (by norm_num) hx.le] at h
  have hu : √x ≤ (2:ℝ)^ν / c * baseRate β ν n * |sensitivity κ n i| := by
    have hl := (div_le_iff₀ (by positivity)).mp h
    have he : √x*x^ν = √(n:ℝ)*baseRate β ν n := sqrt_effective_eq_sqrt hb hv (by positivity)
    rw [sensitivity,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < c*x^ν)
    calc
      _ = (√(n:ℝ)*baseRate β ν n)*c := by rw [← he];ring
      _ ≤ (√(n:ℝ)*baseRate β ν n)*(|κ i| *(2^ν*x^ν)) :=
        mul_le_mul_of_nonneg_left hl (by unfold baseRate;positivity)
      _ = _ := by field_simp
  have hh : R/|sensitivity κ n i| * √x ≤ R*(2^ν/c)*baseRate β ν n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left hu hr).trans_eq (by ring)
  have hq := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_sqrt hx.le] at hq
  exact (le_div_iff₀ hx).mpr hq

def sobolevCost (β ν c L R E : ℝ) :=
  2*(R*((2:ℝ)^ν/c))^2 + 34*((2+(β/4)⁻¹)*L)^4*E

theorem base_cost_le (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n)
    (hl : 1 ≤ log n) (op : Diagonal freq κ ν c C) (hr : 0 ≤ R)
    {g : ℕ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (he : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E) :
    (∑' i, baseCost (Finset.range (cutoff β ν n)) (fun i => noiseLevel n (freq i))
      (fun _ => R) (sensitivity κ n) g i) ≤
      ENNReal.ofReal (sobolevCost β ν c (log n) R E*(baseRate β ν n)^2) := by
  let F := Finset.range (cutoff β ν n)
  let z := (R*((2:ℝ)^ν/c)*baseRate β ν n)^2/effective β ν n
  let w := 34*((2+(β/4)⁻¹)*log n)^4*baseRate β ν n^2
  have hx : 0 < effective β ν n := by unfold effective;positivity
  have hz : 0 ≤ z := by unfold z;positivity
  have hw : 0 ≤ w := by unfold w;positivity
  let U := fun i => if i ∈ F then ENNReal.ofReal z else 0
  have hs : (∑' i, U i) ≤ ENNReal.ofReal (2*(R*((2:ℝ)^ν/c)*baseRate β ν n)^2) := by
    rw [tsum_eq_sum (s := F) fun i hi => by simp [U,hi]]
    simp only [U,Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,nsmul_eq_mul,
      F,Finset.card_range]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (cutoff_bounds hb hv hn).2.2.2 hz).trans_eq ?_)
    unfold z
    field_simp
  refine le_trans (b := (∑' i, U i) + ENNReal.ofReal w *
    (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2))) ?_ ?_
  · rw [← ENNReal.tsum_mul_left,← tsum_add]
    refine tsum_le_tsum fun i => ?_
    by_cases hi : i ∈ F
    · simp only [baseCost,Finset.mem_coe,show i ∈ Finset.range (cutoff β ν n) from hi,
        U,hi,ite_true]
      exact (ENNReal.ofReal_le_ofReal (sq_abs_sensitivity_le hb hv hn op hr i
        (Finset.mem_range.mp hi))).trans le_self_add
    refine le_trans ?_ le_add_self
    rw [baseCost,ite_eq_right (show i ∉ (↑F : Set ℕ) from hi),← ENNReal.ofReal_mul hw]
    exact ENNReal.ofReal_le_ofReal (high_bias_le hb hv hn hl i
      (le_of_not_gt (mt Finset.mem_range.mpr hi)) (g i))
  refine (add_le_add hs (mul_le_mul' le_rfl he)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hw,← ENNReal.ofReal_add (by positivity) (mul_nonneg hw hE)]
  unfold w sobolevCost
  congr 1
  ring

end NonparametricBayes.HeavyTailedSeries

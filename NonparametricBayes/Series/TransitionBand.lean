/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BlockLaplace

/-! # The polynomial transition band
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. A full block of coordinates has
prior scale comparable to the standard error, while the average
true standardized signal energy there tends to zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def bandIndex (α : ℝ) (n : ℕ) := Finset.Ico (cutoff α 0 n) (2*cutoff α 0 n)

def bandFloor (α : ℝ) := ((4:ℝ)^(1/2+α))⁻¹

theorem bandFloor_pos (α : ℝ) : 0 < bandFloor α := by unfold bandFloor;positivity

theorem band_card (α : ℝ) (n : ℕ) : (bandIndex α n).card = cutoff α 0 n := by
  rw [bandIndex,Nat.card_Ico]
  omega

variable {α β E : ℝ} {n : ℕ} {g : ℕ → ℝ}

theorem band_scale (ha : 0 < α) (hn : 0 < n) (i) (hi : i ∈ bandIndex α n) :
    bandFloor α ≤ √(n:ℝ)*powerScale α (freq i) ∧ √(n:ℝ)*powerScale α (freq i) ≤ 1 := by
  let x := effective α 0 n
  obtain ⟨_,_,_,hu⟩ := cutoff_bounds ha (le_refl 0) hn
  have hx : 0 < x := by unfold x effective;positivity
  obtain ⟨hi',hi''⟩ := Finset.mem_Ico.mp hi
  have h₁ : x ≤ freq i := effective_le_freq hi'
  have h₂ : freq i ≤ 4*x := by
    have h : freq i ≤ 2*(cutoff α 0 n:ℝ) := by
      unfold freq
      exact_mod_cast (show i+1 ≤ 2*cutoff α 0 n from hi'')
    unfold x;linarith
  have he : x^(1/2+α) = √(n:ℝ) := by
    simpa using effective_rpow_eq_sqrt ha (le_refl 0) (by positivity : 0 < (n:ℝ))
  have hp := zero_lt_one.trans_le (freq_ge i)
  rw [powerScale,rpow_neg hp.le,← div_eq_mul_inv,← he]
  constructor
  · rw [bandFloor,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (x^_)]
    rw [← mul_rpow (by norm_num) hx.le]
    exact rpow_le_rpow hp.le h₂ (by positivity)
  exact (div_le_one (by positivity)).mpr (rpow_le_rpow hx.le h₁ (by positivity))

theorem sum_bandIndex_le_effective (_ha : 0 < α) (hb : 0 < β) (hn : 0 < n)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E)
    (hE : 0 ≤ E) :
    (∑ i ∈ bandIndex α n, (g i)^2) ≤ effective α 0 n ^ (-(2*β))*E := by
  have hx : 0 < effective α 0 n := by unfold effective;positivity
  have hm (i) : 0 ≤ frequencyWeight β i * (g i)^2 := by unfold frequencyWeight;positivity
  have hh := (sum_le_tsum (f := fun i => ENNReal.ofReal (frequencyWeight β i*(g i)^2))
    (bandIndex α n)).trans hg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hm i),ENNReal.ofReal_le_ofReal_iff hE] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc,rpow_neg hx.le,← div_eq_inv_mul]
  exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (by positivity)).mpr
    (rpow_le_rpow hx.le (effective_le_freq (Finset.mem_Ico.mp hi).1) (by positivity)))

theorem eventually_sq_le_card_bandIndex (ha : 0 < α) (hb : α < β)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E)
    (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, (√(n:ℝ))^2 * (∑ i ∈ bandIndex α n, (g i)^2) ≤ (bandIndex α n).card/2 := by
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2*(β-α))).comp
    (tendsto_effective ha (le_refl 0))).mul_const E
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop (0:ℕ)] with n h hn
  let x := effective α 0 n
  have hx : 0 < x := by unfold x effective;positivity
  have hi : x^(-(2*(β-α)))*E < 1/2 := h
  have he : x^(1/2+α) = √(n:ℝ) := by
    simpa using effective_rpow_eq_sqrt ha (le_refl 0) (by positivity : 0 < (n:ℝ))
  rw [band_card,← he]
  refine (mul_le_mul_of_nonneg_left (sum_bandIndex_le_effective ha (ha.trans hb) hn hg hE)
    (sq_nonneg _)).trans ?_
  change (x^(1/2+α))^2*(x^(-(2*β))*E) ≤ _
  rw [← rpow_mul_natCast hx.le,← mul_assoc,← rpow_add hx]
  push_cast
  rw [show (1/2+α)*2+ -(2*β) = 1+ -(2*(β-α)) by ring,rpow_add hx,rpow_one,mul_assoc]
  have hj : x ≤ (cutoff α 0 n:ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left hi.le hx.le]

end NonparametricBayes.HeavyTailedSeries

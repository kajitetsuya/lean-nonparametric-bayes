/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.SignalCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A schedule for the varying block design
Nieman and Szabó, arXiv:2504.03321v1, (11)–(16), PDF pp. 6–7.
The grid has deterministic unseen directions despite the
log-cardinality and tail cutoff requirements.
-/
@[expose] public section
noncomputable section
open Filter Real
open scoped Topology
namespace NonparametricBayes.SpikeSlabGrid

def stage (n : ℕ) := ⌊(n:ℝ)^((1:ℝ)/10)⌋₊

def dimension (n : ℕ) : ℝ := stage n + (1:ℝ)

/-- The inverse of the dimension. -/
def threshold (n : ℕ) := (dimension n)⁻¹

def information (n : ℕ) := n*(threshold n)^2

theorem one_le_dimension (n : ℕ) : 1 ≤ dimension n := by unfold dimension; simp

theorem dimension_pos (n : ℕ) : 0 < dimension n := zero_lt_one.trans_le (one_le_dimension n)

theorem root_power_eq (n : ℕ) : ((n:ℝ)^((1:ℝ)/10))^10 = n := by
  rw [← rpow_mul_natCast (Nat.cast_nonneg _),show (1:ℝ)/10*((10:ℕ):ℝ) = 1 by norm_num,rpow_one]

theorem sample_lt (n : ℕ) : (n:ℝ) < dimension n ^ 10 := by
  refine (root_power_eq n).symm.trans_lt ?_
  exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by decide)

theorem sample_le (n : ℕ) : n ≤ (stage n+1)^10 := by
  have hh := (sample_lt n).le
  unfold dimension at hh
  exact_mod_cast hh

theorem dimension_le {n : ℕ} (hn : 1 ≤ n) : dimension n ^ 10 ≤ 1024*(n:ℝ) := by
  let x := (n:ℝ)^((1:ℝ)/10)
  have hx : 1 ≤ x := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hi : dimension n ≤ 2*x := by
    unfold dimension stage
    linarith [Nat.floor_le (zero_le_one.trans hx)]
  refine (pow_le_pow_left₀ (dimension_pos n).le hi 10).trans_eq ?_
  unfold x
  rw [mul_pow,root_power_eq]
  norm_num

theorem tendsto_stage : Tendsto stage atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp
    tendsto_natCast_atTop_atTop)

theorem tendsto_dimension_atTop : Tendsto dimension atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop.comp tendsto_stage)

theorem tendsto_threshold : Tendsto threshold atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_dimension_atTop

theorem dimension_pow_div_le_information {n : ℕ} (hn : 1 ≤ n) :
    (dimension n)^8 / 1024 ≤ information n := by
  have hp := dimension_pos n
  rw [information,threshold,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [dimension_le hn]

theorem tendsto_information : Tendsto information atTop atTop := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 8 ≠ 0)).comp tendsto_dimension_atTop
  refine tendsto_atTop_mono' atTop ?_ (ht.atTop_mul_const (by norm_num : (0:ℝ) < 1/1024))
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Function.comp_apply,mul_one_div] using dimension_pow_div_le_information hn

theorem tendsto_log_card_label :
    Tendsto (fun n : ℕ => log (Fintype.card (Label (stage n))) / information n)
      atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp tendsto_dimension_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (11264:ℝ))).div_atTop ht) ?_ ?_
  · exact .of_forall fun n => div_nonneg (log_nonneg (by exact_mod_cast grid_card_pos (stage n)))
      (by unfold information;positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp := dimension_pos n
  have hu : log (Fintype.card (Label (stage n))) ≤ 11*dimension n ^ 5 := log_card_label_le _
  refine le_trans
      (div_le_div₀ (by positivity) hu (by positivity) (dimension_pow_div_le_information hn)) ?_
  change 11*dimension n^5 / (dimension n^8/1024) ≤ 11264/(dimension n)^3
  exact le_of_eq (by field_simp;ring)

theorem sample_log_le {n : ℕ} (hn : 1 ≤ n) : log n ≤ 10*log (dimension n) := by
  have hh := log_le_log (by positivity : (0:ℝ) < n) (sample_lt n).le
  rw [log_pow] at hh
  norm_num at hh
  exact hh

theorem eventually_rank_below_cutoff_le :
    ∀ᶠ n : ℕ in atTop, dimension n ≤ (n/(log n)^2)^((1:ℝ)/9) := by
  have hl := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 1,
    (hl.comp tendsto_dimension_atTop).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/102400))]
      with n hn hh
  have hp := dimension_pos n
  have hi : (1:ℝ) < n := by exact_mod_cast hn
  have hlog := log_pos hi
  have ht : (log (dimension n))^(2:ℝ)/(dimension n)^(1:ℝ) < 1/102400 := hh
  rw [rpow_two,rpow_one,div_lt_iff₀ hp] at ht
  have hu := pow_le_pow_left₀ hlog.le (sample_log_le hn.le) 2
  have hw : (log n)^2 ≤ dimension n/1024 := by linarith
  have he : dimension n ^ 9 ≤ n/(log n)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ dimension n ^ 9 by positivity),
      dimension_le hn.le]
  have h := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/9)
  rwa [← rpow_natCast_mul hp.le,show ((9:ℕ):ℝ)*(1/9) = 1 by norm_num,rpow_one] at h

end NonparametricBayes.SpikeSlabGrid

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeCutoff

/-! # Exact power cutoffs and their divergence
Castillo (2017), (12), p. 2080. The bracket is inclusive on
the left. Outside its natural domain the definition returns
zero, which does not change any of the limits.
-/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace NonparametricBayes

def powerDepth (D x : ℝ) : ℕ :=
  if h : 1 ≤ x ∧ 1 < D then (exists_nat_pow_near h.1 h.2).choose else 0

theorem powerDepth_iff {D x : ℝ} (hD : 1 < D) (hx : 1 ≤ x) (j : ℕ) :
    j ≤ powerDepth D x ↔ D^j ≤ x := by
  have hh := (exists_nat_pow_near hx hD).choose_spec
  rw [powerDepth,dite_eq_left ⟨hx,hD⟩]
  constructor
  · intro hj
    exact (pow_le_pow_right₀ hD.le hj).trans hh.1
  intro hj
  by_contra! he
  exact (hh.2.trans_le (pow_le_pow_right₀ hD.le he)).not_ge hj

theorem tendsto_powerDepth {D : ℝ} (hD : 1 < D) {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => powerDepth D (x n)) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [hx.eventually (eventually_ge_atTop (D^j))] with n hn
  exact (powerDepth_iff hD ((one_le_pow₀ hD.le).trans hn) j).mpr hn

def depthBase (δ : ℝ) := (2:ℝ)^(1+2*δ)

theorem depthBase_gt {δ : ℝ} (hδ : 0 < δ) : 1 < depthBase δ :=
  one_lt_rpow one_lt_two (by positivity)

theorem depthBase_eq (δ : ℝ) : depthBase δ = 2 / ((2:ℝ)^(-δ))^2 := by
  unfold depthBase
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,rpow_neg zero_le_two,
    inv_pow,div_inv_eq_mul,mul_comm (2:ℝ) δ,← rpow_mul_natCast zero_le_two]
  norm_num

theorem castillo_depth_iff {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) (j : ℕ) :
    j ≤ powerDepth (depthBase δ) x ↔ (2:ℝ)^j ≤ x^(1/(2*δ+1)) := by
  have hp : 0 < 2*δ+1 := by positivity
  have hx' : 0 ≤ x := zero_le_one.trans hx
  rw [powerDepth_iff (depthBase_gt hδ) hx,depthBase,
    ← rpow_le_rpow_iff (by positivity : 0 ≤ (2:ℝ)^j) (by positivity : 0 ≤ x^(1/(2*δ+1))) hp,
    ← rpow_mul hx',one_div,inv_mul_cancel₀ hp.ne',rpow_one,add_comm (1:ℝ),
    ← rpow_natCast_mul zero_le_two,← rpow_mul_natCast zero_le_two,mul_comm (j:ℝ)]

def pureDepth (δ : ℝ) (n : ℕ) := powerDepth (depthBase δ) n

def logDepth (δ : ℝ) (n : ℕ) := powerDepth (depthBase δ) (n/log n)

theorem tendsto_pureDepth {δ : ℝ} (hδ : 0 < δ) : Tendsto (pureDepth δ) atTop atTop :=
  tendsto_powerDepth (depthBase_gt hδ) tendsto_natCast_atTop_atTop

theorem tendsto_div_log_atTop : Tendsto (fun n : ℕ => (n:ℝ)/log n) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have ht := tendsto_log_sample_ratio_zero.const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 1] with n hn hn'
  have hp : (1:ℝ) < n := by exact_mod_cast hn'
  rw [← mul_div_assoc,div_lt_one (zero_lt_one.trans hp)] at hn
  exact (le_div_iff₀ (log_pos hp)).mpr hn.le

theorem tendsto_logDepth {δ : ℝ} (hδ : 0 < δ) : Tendsto (logDepth δ) atTop atTop :=
  tendsto_powerDepth (depthBase_gt hδ) tendsto_div_log_atTop

end NonparametricBayes

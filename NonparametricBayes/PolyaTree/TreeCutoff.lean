/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # A dyadic cutoff that balances posterior split errors
Castillo (2017), (15), p. 2083. Choose an integer depth by
bracketing a positive real number between consecutive powers.
-/
@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace NonparametricBayes

def holderSupRate (α : ℝ) (n : ℕ) := (log n/(n:ℝ))^(α/(1+2*α))

theorem tendsto_log_sample_ratio_zero :
    Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) :=
  (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

theorem tendsto_holderSupRate {α : ℝ} (ha : 0 < α) :
    Tendsto (holderSupRate α) atTop (𝓝 0) := by
  have he : 0 < α/(1+2*α) := by positivity
  have h := ((continuous_rpow_const he.le).tendsto 0).comp tendsto_log_sample_ratio_zero
  rw [zero_rpow he.ne'] at h
  exact h

theorem exists_balanced_power_cut {b d γ : ℝ} (hb : 0 < b) (hd : 1 < d)
    (hg : 0 < γ) (he : d = 2/b^2) (hf : b = d^(-γ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m+1:ℝ)*2^m ≤ n*(b^m)^2 ∧ b^m ≤ A*(log n/(n:ℝ))^γ := by
  have hd' := log_pos hd
  have hd₀ := zero_lt_one.trans hd
  let K := (log d)⁻¹+1
  have hk : 0 < K := by unfold K; positivity
  have hk' : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨(d*K)^γ,by positivity,?_⟩
  have h₁ := tendsto_log_sample_ratio_zero.const_mul K
  rw [mul_zero] at h₁
  have h₂ := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one),h₂,eventually_gt_atTop 0]
    with n hn hln hn'
  change (1:ℝ) ≤ log n at hln
  have hl := zero_lt_one.trans_le hln
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [← mul_div_assoc,div_lt_one hp] at hn
  have hx : 1 ≤ (n:ℝ)/(K*log n) := (one_le_div (by positivity)).mpr hn.le
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hx hd
  have hm₀ := (le_div_iff₀ (by positivity)).mp hm
  have hm₁ : d^m ≤ (n:ℝ) := hm.trans
    (div_le_self hp.le (one_le_mul_of_one_le_of_one_le hk' hln))
  have hlog := log_le_log (by positivity) hm₁
  rw [log_pow] at hlog
  have hbound : (m:ℝ)+1 ≤ K*log n := by
    unfold K
    rw [add_mul,inv_mul_eq_div,one_mul]
    exact add_le_add ((le_div_iff₀ hd').mpr hlog) hln
  refine ⟨m,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left hbound (pow_pos hd₀ m).le).trans hm₀
    rw [he,div_pow,← pow_mul,mul_comm 2 m,pow_mul,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at hh
    rw [mul_comm (m+1:ℝ)]
    exact hh
  rw [hf,← rpow_mul_natCast hd₀.le,mul_comm (-γ),rpow_natCast_mul hd₀.le]
  rw [rpow_neg (by positivity),← inv_rpow (by positivity),← mul_rpow (by positivity) (by positivity)]
  apply rpow_le_rpow (by positivity) _ hg.le
  rw [pow_succ,div_lt_iff₀ (by positivity)] at hm'
  field_simp
  linarith

theorem exists_holderSupRate_cut {α : ℝ} (ha : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m+1:ℝ)*2^m ≤ n*(((2:ℝ)^(-α))^m)^2 ∧ ((2:ℝ)^(-α))^m ≤ A*holderSupRate α n := by
  let b := (2:ℝ)^(-α)
  let d := (2:ℝ)^(1+2*α)
  have hh : 0 < 1+2*α := by positivity
  have hd : 1 < d := one_lt_rpow one_lt_two hh
  have he : d = 2/b^2 := by
    unfold d b
    rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      inv_pow,div_inv_eq_mul,mul_comm (2:ℝ) α,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hf : b = d^(-(α/(1+2*α))) := by
    unfold b d
    rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp
  exact exists_balanced_power_cut (by positivity) hd (by positivity : 0 < α/(1+2*α)) he hf

end NonparametricBayes

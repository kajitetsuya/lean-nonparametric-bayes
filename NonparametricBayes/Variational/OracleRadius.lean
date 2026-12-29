/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GaussianRadius
public import NonparametricBayes.Variational.GridSchedule

/-! # The oracle rate for the missed-cell arrays
Nieman and Szabó, arXiv:2504.03321v1, PDF pp. 6–8. Every
component has the same small-ball radius. Its information
diverges, yet even multiplying that radius by log n leaves
it below the prescribed threshold.
-/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace NonparametricBayes.SpikeSlabGrid

theorem axis_card (n : ℕ) : (Fintype.card (Axis (stage n)):ℝ) = dimension n := by
  simp [dimension,Axis]

theorem exp_le_euclideanMass {J : Type*} [Fintype J] [Nonempty J]
    {d n : ℝ} (hd : (Fintype.card J:ℝ) = d)
    (hd' : 8 ≤ d) (hp : normalUnitCost ≤ d) (hn : d^10 ≤ 1024*n) :
    exp (-(n*(d⁻¹^2)^2)) ≤ euclideanMass J (d⁻¹^2) := by
  have h : 0 < d := by linarith
  have hw : 0 < d⁻¹^2 := by positivity
  have hu : d⁻¹^2 ≤ (Fintype.card J:ℝ) := by
    rw [hd]
    have h₁ := (inv_le_one₀ h).mpr (by linarith : 1 ≤ d)
    nlinarith [inv_pos.mpr h]
  refine le_trans ?_ (card_mul_normalUnitMass_le_euclideanMass J hw hu)
  rw [← le_log_iff_exp_le (by have := normalUnitMass_mem_Ioo_zero.1;positivity),log_pow,hd,
    log_mul (by positivity) normalUnitMass_mem_Ioo_zero.1.ne',log_div hw.ne' h.ne',
    log_pow,log_inv]
  push_cast
  have ht : d^6/1024 ≤ n*(d⁻¹^2)^2 := by
    rw [inv_pow,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h₁ : 4096 ≤ d^4 :=
    (show (4096:ℝ) = 8^4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hd' 4)
  unfold normalUnitCost at hp
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg d),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) h.le,mul_le_mul_of_nonneg_left hp h.le]

theorem exists_common_radius {K : ℝ} (hk : 1 ≤ K) :
    ∃ ε : ℕ → ℝ, ∀ n : ℕ, 1 ≤ n → BallEquation (Axis (stage n)) K n (ε n) := by
  have he (n : ℕ) : ∃ e, 1 ≤ n → BallEquation (Axis (stage n)) K n e := by
    by_cases hn : 1 ≤ n
    · obtain ⟨e,h,_⟩ := existsUnique_ballEquation (Axis (stage n))
        (zero_lt_one.trans_le hk) (show 0 < (n:ℝ) by positivity)
      exact ⟨e,fun _ => h⟩
    exact ⟨1,fun h => (hn h).elim⟩
  choose ε hε using he
  exact ⟨ε,hε⟩

variable {K : ℝ} {ε : ℕ → ℝ}

theorem eventually_le_sq_threshold (hk : 1 ≤ K)
    (he : ∀ᶠ n in atTop, BallEquation (Axis (stage n)) K n (ε n)) :
    ∀ᶠ n in atTop, ε n ≤ threshold n ^ 2 := by
  filter_upwards
      [he,eventually_ge_atTop 1,tendsto_dimension_atTop.eventually (eventually_ge_atTop 8),
    tendsto_dimension_atTop.eventually (eventually_ge_atTop normalUnitCost)] with n h hn hd hp
  have hi := dimension_pos n
  have hh := exp_le_euclideanMass (axis_card n) hd hp (dimension_le hn)
  refine ballEquation_compare_le _ (zero_lt_one.trans_le hk) (by positivity) h
    (by unfold threshold;positivity) (hh.trans ?_)
  exact euclideanMass_mono _ (le_mul_of_one_le_left (sq_nonneg _) hk)

theorem common_radius_limits (hk : 1 ≤ K)
    (he : ∀ᶠ n in atTop, BallEquation (Axis (stage n)) K n (ε n)) :
    Tendsto (fun n : ℕ => n*(ε n)^2) atTop atTop ∧
    Tendsto (fun n : ℕ => ε n / threshold n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => log n*ε n/threshold n) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, max (threshold n) (log n*ε n) = threshold n := by
  have hb := eventually_le_sq_threshold hk he
  have hp (n) : 0 < threshold n := inv_pos.mpr (dimension_pos n)
  have h₁ : Tendsto (fun n : ℕ => ε n / threshold n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_threshold ?_ ?_
    · exact he.mono fun n h => div_nonneg h.1.le (hp n).le
    exact hb.mono fun n h => (div_le_iff₀ (hp n)).mpr (by rwa [← sq])
  have h₂ : Tendsto (fun n : ℕ => log n*ε n/threshold n) atTop (𝓝 0) := by
    have ht :=
        (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_dimension_atTop).const_mul 10
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [he,eventually_ge_atTop 1] with n h hn
      exact div_nonneg (mul_nonneg (log_nonneg (by exact_mod_cast hn)) h.1.le) (hp n).le
    filter_upwards [hb,he,eventually_ge_atTop 1] with n h hpos hn
    have hl := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    have hh := (div_le_iff₀ (hp n)).mpr
      (show ε n ≤ threshold n * threshold n by rwa [← sq])
    rw [mul_div_assoc]
    refine (mul_le_mul (sample_log_le hn) hh (div_nonneg hpos.1.le (hp n).le)
      (mul_nonneg (by norm_num) (log_nonneg (one_le_dimension n)))).trans_eq ?_
    simp [threshold,div_eq_mul_inv,mul_assoc]
  have hz := (tendsto_threshold.pow 2).const_mul K
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
  refine ⟨?_,h₁,h₂,?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_dimension_atTop.atTop_mul_const normalUnitCost_pos)
    filter_upwards [hb,he,hz.eventually (gt_mem_nhds zero_lt_one)] with n h hh hi
    have hu :=
        card_mul_normalUnitCost_le_neg (Axis (stage n)) (mul_pos (zero_lt_one.trans_le hk) hh.1)
      ((mul_le_mul_of_nonneg_left h (zero_le_one.trans hk)).trans hi.le)
    rwa [hh.2,log_exp,neg_neg,axis_card] at hu
  filter_upwards [h₂.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact max_eq_left ((div_lt_one (hp n)).mp hn).le

end NonparametricBayes.SpikeSlabGrid

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SwitchSelection
public import NonparametricBayes.Mixture.PowerLogRate

/-! # A real hyperparameter grid within a single mesh ball
Rousseau and Szabó, arXiv:1504.04814v3, (2.1)–(2.4),
PDF pp. 6–7. Zero-based real labels in separate intervals
allow one fixed family of priors on the union of the rows.
The oracle threshold and both multipliers are specified.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal Topology
namespace NonparametricBayes.SwitchGrid
attribute [local instance] discreteOption measurableSingletonClass_option
    isProbabilityMeasure_tokenLaw

def tokens (n : ℕ) := 2^n

theorem neZero_tokens (n : ℕ) : NeZero (tokens n) := ⟨by unfold tokens;positivity⟩

attribute [local instance] neZero_tokens

def meshWidth (n : ℕ) := 1/((n:ℝ)+1)

def tag (n : ℕ) (i : Fin (tokens n)) := 2*(n:ℝ) + i.val/((tokens n:ℝ)*(n+1))

theorem tag_mem_Ico_two_mul (n : ℕ) (i : Fin (tokens n)) :
    tag n i ∈ Ico (2*(n:ℝ)) (2*n+meshWidth n) := by
  have ht : 0 < (tokens n:ℝ) := by unfold tokens;positivity
  refine ⟨le_add_of_nonneg_right (by positivity),add_lt_add_right ?_ _⟩
  have hi : (i.val:ℝ) < tokens n := by exact_mod_cast i.isLt
  rw [meshWidth,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_lt_mul_of_pos_right hi (by positivity)

theorem tag_injective : Function.Injective (fun p : Σ n, Fin (tokens n) => tag p.1 p.2) := by
  have h (n m : ℕ) (i : Fin (tokens n)) (j : Fin (tokens m)) (hn : n < m) :
      tag n i < tag m j := by
    have hp : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
    have hu : meshWidth n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    linarith [(tag_mem_Ico_two_mul n i).2,(tag_mem_Ico_two_mul m j).1]
  rintro ⟨n,i⟩ ⟨m,j⟩ he
  change tag n i = tag m j at he
  rcases lt_trichotomy n m with hn|hn|hn
  · exact ((h n m i j hn).ne he).elim
  · subst m
    have hv : 0 < (tokens n:ℝ) * (n+1) := by unfold tokens; positivity
    have hh := (div_left_inj₀ hv.ne').mp (add_left_cancel (show
      2*(n:ℝ)+i.val/((tokens n:ℝ)*(n+1)) = 2*n+j.val/((tokens n:ℝ)*(n+1)) from he))
    exact congrArg (Sigma.mk n) (Fin.ext (by exact_mod_cast hh))
  exact ((h m n j i hn).ne he.symm).elim

theorem dist_tag_lt_meshWidth (n : ℕ) (i j : Fin (tokens n)) :
    dist (tag n i) (tag n j) < meshWidth n := by
  rw [Real.dist_eq,abs_lt]
  have hi := tag_mem_Ico_two_mul n i
  have hj := tag_mem_Ico_two_mul n j
  constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]

theorem tendsto_meshWidth : Tendsto meshWidth atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem inv_tokens_le_layerDecay (n : ℕ) :
    (tokens n:ℝ≥0∞)⁻¹ ≤ layerDecay ((1/2:ℝ)*n) := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  have he : exp (1/2) ≤ (2:ℝ) := (le_log_iff_exp_le zero_lt_two).mp (by linarith)
  have hu : exp (1/2*n) ≤ (tokens n:ℝ) := by
    rw [mul_comm,exp_natCast_mul,tokens,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (exp_pos _).le he n
  rw [layerDecay,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos _)]
  exact ENNReal.inv_le_inv.mpr (by simpa using ENNReal.ofReal_le_ofReal hu)

def rate := powerLogRate (1/2) 1

def radius (n : ℕ) := log n*rate n

def nearMass (n : ℕ) := layerDecay ((n:ℝ)*rate n ^ 2)

theorem rate_square_eq {n : ℕ} (_hn : 0 < n) :
    (rate n)^2 = log n * log n / (n:ℝ) := by
  rw [rate,powerLogRate,rpow_one,mul_pow,← rpow_mul_natCast (Nat.cast_nonneg _),
    show -(1/2:ℝ)*((2:ℕ):ℝ) = -1 by norm_num,rpow_neg_one,sq]
  ring

theorem tendsto_radius : Tendsto radius atTop (𝓝 0) := by
  refine (tendsto_powerLogRate (by norm_num : (1:ℝ)/1024 < 1/2) 2).congr fun n => ?_
  rw [radius,rate,powerLogRate,powerLogRate,rpow_one,rpow_two]
  ring

theorem tendsto_nearMass : Tendsto nearMass atTop (𝓝 0) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun n : ℕ => n*(rate n)^2) atTop atTop := by
    refine ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hl).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (log n)^2 = _
    rw [rate_square_eq hn,mul_div_cancel₀ _ (by positivity),sq]
  have he := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  rw [ENNReal.ofReal_zero] at he
  exact he

theorem valid_rows :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < rate n ∧ rate n ≤ radius n ∧
      0 < radius n ∧ 3*radius n < 1 ∧ nearMass n < 1 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
    powerLogRate_pos (1/2) 1,tendsto_radius.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/3)),tendsto_nearMass.eventually (gt_mem_nhds zero_lt_one)]
      with n h hn hp hu hh
  have h₁ : 0 < rate n := hp
  have h₂ : rate n ≤ radius n := le_mul_of_one_le_left h₁.le h
  exact ⟨hn,h₁,h₂,h₁.trans_le h₂,by linarith,hh⟩

end NonparametricBayes.SwitchGrid

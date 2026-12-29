/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ParametricExceptions

/-! # Bounded information cannot support universal fixed multipliers
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4, PDF pp. 26–27 and 35, and Remark 3, p. 10.
The condition on the rate can hold with one or more covariates.
All output laws use the same rule at all constant truths.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open InformationTheory
open scoped Topology

def smoothness (n : ℕ) := ((n:ℝ)^2)⁻¹
def nonparametric (n : ℕ) :=
  smoothness n ^ (1/3:ℝ)*(log n/n)^(1/3:ℝ)
def rate (p : ℝ) (n : ℕ) := √(log p/n) + nonparametric n

theorem price_bounds :
    ∀ᶠ n : ℕ in atTop, 0 < smoothness n ∧
      smoothness n ≤ nonparametric n ∧ √(n:ℝ)*nonparametric n ≤ 1 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1)] with n hn he
  have hu : 1 ≤ log n := he
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  have hp : 0 < (n:ℝ) := by positivity
  have hl := zero_lt_one.trans_le hu
  have hs : 0 < smoothness n := by unfold smoothness;positivity
  have h₁ : 0 ≤ nonparametric n := by unfold nonparametric;positivity
  have h₂ : (nonparametric n)^3 = smoothness n*(log n/n) := by
    rw [nonparametric,mul_pow,← rpow_mul_natCast hs.le,← rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨hs,?_,?_⟩
  · have hv : smoothness n^3 ≤ (nonparametric n)^3 := by
      rw [h₂,show smoothness n^3 = smoothness n * smoothness n^2 by ring]
      apply mul_le_mul_of_nonneg_left _ hs.le
      unfold smoothness
      rw [inv_pow,inv_eq_one_div]
      have h₁ : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
      have h₂ : (n:ℝ) ≤ ((n:ℝ)^2)^2 := h₁.trans (by nlinarith)
      exact (one_div_le_one_div_of_le hp h₂).trans (div_le_div_of_nonneg_right hu hp.le)
    exact le_of_not_gt fun he => hv.not_gt (pow_lt_pow_left₀ he h₁ (by decide))
  have hx : √(n:ℝ) ≤ n := sqrt_le_self_iff.mpr (.inr h)
  have hb : (√(n:ℝ)*nonparametric n)^3 ≤ 1 := by
    rw [mul_pow,h₂,pow_succ (√(n:ℝ)) 2,sq_sqrt hp.le,smoothness]
    field_simp
    nlinarith [mul_le_mul hx (log_le_self hp.le) hl.le hp.le]
  exact le_of_not_gt fun he => hb.not_gt (one_lt_pow₀ he (by decide))

theorem eventually_rate_le (p : ℝ) : ∀ᶠ n : ℕ in atTop, √(n:ℝ)*rate p n ≤ √(log p)+1 := by
  filter_upwards [price_bounds,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [rate,mul_add,← sqrt_mul (by positivity),mul_div_cancel₀ _ (by positivity)]
  exact add_le_add le_rfl h.2.2

theorem tendsto_rate_zero (p : ℝ) : Tendsto (rate p) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (√(log p)+1)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [price_bounds] with n hn
    exact add_nonneg (sqrt_nonneg _) (hn.1.le.trans hn.2.1)
  filter_upwards [eventually_rate_le p,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h

variable {X Θ : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)]
    (P : ∀ n, ℝ → Measure (X n)) [∀ n u, IsProbabilityMeasure (P n u)]
    (R : ∀ n, Kernel (X n) (Θ n)) [∀ n, IsMarkovKernel (R n)]
    (D : ∀ n, Θ n → ℝ → ℝ)

def succeeds (p u : ℝ) :=
  ∃ M : ℝ, 0 < M ∧ Tendsto (fun n => ∫⁻ x, R n x {θ | M*rate p n < D n θ u} ∂P n u)
    atTop (𝓝 0)

theorem countable_success (hd : ∀ n u, Measurable fun θ => D n θ u)
    (ht : ∀ n θ u v, |u-v| ≤ D n θ u + D n θ v)
    {C : ℝ} (hc : 0 ≤ C)
    (hk : ∀ n u v, klDiv (P n u) (P n v) ≤ ENNReal.ofReal (C*n*(u-v)^2)) (p : ℝ) :
    {u | succeeds P R D p u}.Countable := by
  refine (countable_fast P R D hd ht hc hk).mono ?_
  rintro u ⟨M,hm,he⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (M*(√(log p)+1))
  refine ⟨K,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [eventually_rate_le p] with n hn
  refine lintegral_mono fun _ => measure_mono fun θ hθ => ?_
  change (K:ℝ) < √(n:ℝ)*D n θ u at hθ
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg (n:ℝ))
  linarith [mul_le_mul_of_nonneg_left hn hm.le]

end NonparametricBayes.RegressionTree

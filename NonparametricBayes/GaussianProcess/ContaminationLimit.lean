/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ContaminationBudget

/-! # Uniform limits over attacks as the information increases
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2. Uniformity follows from a common measurable
envelope. There is no requirement that a worst attack exist or
be chosen measurably.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

open scoped Topology

theorem tendsto_innovation_tail {B : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, 3*log n ≤ (B n)^2) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n*(2*exp (-((B n)^2/2))))) atTop (𝓝 0) := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  have hh := ENNReal.tendsto_ofReal ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul 2)
  rw [mul_zero,ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  apply ENNReal.ofReal_le_ofReal
  change n*(2*exp (-((B n)^2/2))) ≤ 2*exp (-(log n/2))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  conv_lhs => lhs;rw [← exp_log (by positivity : 0 < (n:ℝ))]
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem tendsto_coefficient_mul_budget {D : ℝ} {m : ℕ → ℕ} {e T b : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => n*(e n)^2) atTop atTop) :
    Tendsto (fun n => coefficient D*budget n (m n) (e n) (T n) (b n)) atTop atTop := by
  exact (tendsto_atTop_mono (fun n => budget_ge n (m n) (e n) (T n) (b n)) h).const_mul_atTop
    (show 0 < coefficient D by linarith [coefficient_ge D])

theorem tendsto_robustError {B t : ℕ → ℝ}
    (hB : ∀ᶠ n : ℕ in atTop, 3*log n ≤ (B n)^2)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => robustError n (B n) (t n)) atTop (𝓝 0) := by
  have hp := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  have hu := ENNReal.Tendsto.mul_const hp
    (Or.inr (by finiteness : ENNReal.ofReal (exp 1)+1 ≠ ∞))
  simpa only [robustError,price,Function.comp_apply,ENNReal.ofReal_zero,zero_mul,zero_add]
      using (tendsto_innovation_tail hB).add hu

theorem uniform_contraction_over_contamination {I : ℕ → Type*} {B t : ℕ → ℝ}
    {p : ∀ n, I n → ℝ≥0∞}
    (hB : ∀ᶠ n : ℕ in atTop, 3*log n ≤ (B n)^2)
    (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ n in atTop, ∀ i, p n i ≤ robustError n (B n) (t n)) :
    Tendsto (fun n => ⨆ i, p n i) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_robustError hB ht) (.of_forall fun _ => bot_le) (h.mono fun _ hh => iSup_le hh)

end NonparametricBayes.RobustRegression

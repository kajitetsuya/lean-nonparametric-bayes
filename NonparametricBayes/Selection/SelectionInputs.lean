/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ParametricMass

/-! # Evidence conditions for the two directions of model selection
GV (2017), pp. 302–303, Corollary 10.26 and (10.38)–(10.39).
The model prior weight and its conditional mass enter separately.
A positive lower separation removes the inner-ball term entirely.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes

theorem innerModel_eq_empty {Θ : Type*} {S : Set Θ} {d : Θ → ℝ} {w : ℝ}
    (h : ∀ θ ∈ S, w < d θ) : innerModel S d w = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun θ ht => (h θ ht.1).not_ge ht.2

theorem tendsto_separated_model_cost {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)]
    {S : ∀ n, Set (Θ n)} {d : ∀ n, Θ n → ℝ}
    (prior : ∀ n, Measure (Θ n)) (a : ℕ → ℝ≥0∞) (ε x U : ℕ → ℝ)
    (hx : ∀ᶠ n in atTop, 0 < x n) (hu : Tendsto U atTop atTop)
    (hsep : ∀ᶠ n in atTop, ∀ θ ∈ S n, U n*x n ≤ d n θ) (M : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (exp (3*(n*(ε n)^2))) *
      (prior n (innerModel (S n) (d n) (M*x n))/a n)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx,hu.eventually (eventually_gt_atTop M),hsep] with n hn hi hs
  rw [innerModel_eq_empty (fun θ hθ => (mul_lt_mul_of_pos_right hi hn).trans_le (hs θ hθ))]
  simp

theorem tendsto_weighted_inner_cost {u a t : ℕ → ℝ≥0∞} {v : ℕ → ℝ}
    (hw : ∀ᶠ n in atTop, 0 < a n ∧ a n ≠ ∞ ∧ u n ≤ a n*t n)
    (ht : Tendsto (fun n => ENNReal.ofReal (exp (3*v n))*t n) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (exp (3*v n))*(u n/a n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw] with n hn
  exact mul_le_mul' le_rfl ((ENNReal.div_le_iff hn.1.ne' hn.2.1).mpr
    (hn.2.2.trans_eq (mul_comm _ _)))

theorem eventually_fixed_weight_ratio_le {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : b ≠ ∞) :
    ∀ᶠ n in atTop, b ≤ a*ENNReal.ofReal (exp (v n)) := by
  have ht := ENNReal.tendsto_ofReal_atTop.comp (tendsto_exp_atTop.comp hv)
  have hf := ENNReal.div_lt_top hb ha.ne'
  filter_upwards [ht.eventually (lt_mem_nhds hf)] with n hn
  by_cases h : a = ∞
  · rw [h,ENNReal.top_mul (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
    exact le_top
  exact ((ENNReal.div_le_iff ha.ne' h).mp (le_of_lt hn)).trans_eq (mul_comm _ _)

theorem tendsto_degree_tail_cost {D c : ℝ} (hc : 0 < c) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/log n) atTop atTop)
    {u : ℕ → ℝ≥0∞} (hu : ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal (exp (-c*k n))) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(3*D))*u n) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (exp (-log n))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hu,hk.eventually (eventually_ge_atTop ((3*D+1)/c)),
    eventually_gt_atTop 1] with n hn h hi
  have hi' : (1:ℝ) < n := by exact_mod_cast hi
  have hp := zero_lt_one.trans hi'
  rw [div_le_div_iff₀ hc (log_pos hi')] at h
  refine (mul_le_mul' le_rfl hn).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),rpow_def_of_pos hp,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

end NonparametricBayes

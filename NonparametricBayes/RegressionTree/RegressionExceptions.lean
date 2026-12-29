/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ConstantLoss

/-! # A shared fixed truth for the two regression failures
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4, PDF pp. 27 and 35. A constant truth
fits the one-split tree exactly. Both designs fail at one fixed
truth no matter how the posterior kernels are chosen.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open scoped Topology

theorem exists_shared_truth {X E : Type*} [MeasurableSpace X] (G : Measure X)
    [IsProbabilityMeasure G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (hv : ‖v‖ = 1)
    {Θ Φ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (Φ n)]
    (R : ∀ n, Kernel (Fin n → ℝ) (Θ n)) [∀ n, IsMarkovKernel (R n)]
    (S : ∀ n, Kernel (Fin n → X × ℝ) (Φ n)) [∀ n, IsMarkovKernel (S n)]
    (f : ∀ n, Θ n → Fin n → ℝ) (w : ∀ n, Θ n → ℝ)
    (z : ∀ n, Φ n → E) (σ : ∀ n, Φ n → ℝ)
    (hf : ∀ n, Measurable (f n)) (hw : ∀ n, Measurable (w n))
    (hz : ∀ n, Measurable (z n)) (hs : ∀ n, Measurable (σ n)) (p : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1,
      (¬ ∃ M : ℝ, 0 < M ∧ Tendsto (fun n => ∫⁻ x, R n x
        {θ | M*rate p n < empirical n (f n θ) (w n θ) u} ∂fixed n u) atTop (𝓝 0)) ∧
      (¬ ∃ M : ℝ, 0 < M ∧ Tendsto (fun n => ∫⁻ x, S n x
        {θ | M*rate p n < normLoss v (z n θ) (σ n θ) u} ∂random G n u) atTop (𝓝 0)) :=
  exists_simultaneous_obstruction G R S
    (fun n θ => empirical n (f n θ) (w n θ))
    (fun n θ => normLoss v (z n θ) (σ n θ))
    (fun n => empirical_measurable (hf n) (hw n))
    (fun n => norm_measurable (hz n) (hs n) v)
    (fun n θ => empirical_triangle n (f n θ) (w n θ))
    (fun n θ => norm_triangle hv (z n θ) (σ n θ)) p

def midpoint (x : ℝ) := decide (x ≤ 1/2)

theorem exists_midpoint (u : ℝ) :
    ∃ a : Bool → ℝ, (∀ x, a (midpoint x) = u) ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, midpoint x = midpoint y → |x-y| ≤ 1/2) := by
  refine ⟨fun _ => u,fun _ => rfl,?_⟩
  intro x hx y hy he
  unfold midpoint at he
  have h₁ := hx.1
  have h₂ := hx.2
  have h₃ := hy.1
  have h₄ := hy.2
  rw [abs_le]
  grind

theorem tendsto_sq_smoothness_div_log :
    Tendsto (fun n : ℕ => n*(smoothness n)^2/log n) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun n : ℕ => 1/log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact div_nonneg (by positivity) (le_of_lt hn)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with n hn hp
  apply div_le_div_of_nonneg_right _ (le_of_lt hn)
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hp
  rw [smoothness,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (by nlinarith [sq_nonneg ((n:ℝ)^2-1)])

end NonparametricBayes.RegressionTree

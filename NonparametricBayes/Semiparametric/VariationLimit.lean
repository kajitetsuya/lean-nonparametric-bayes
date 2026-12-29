/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalAffinity

/-! # Detecting convergence of two moving probability laws
GV (2017), Theorem 12.17, pp. 386–387. Both laws may vary along any filter. The normalization of total variation used here is L¹.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {A X : Type*} {l : Filter A}

theorem tendsto_zero_of_square {f : A → ℝ} (h : Tendsto (fun n => (f n)^2) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,sqrt_sq_eq_abs,sqrt_zero] using h.sqrt

theorem variation_iff [MeasurableSpace X] (P Q : A → Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    Tendsto (fun n => tvDist (P n) (Q n)) l (𝓝 0) ↔
    Tendsto (fun n => affinity (P n) (Q n)) l (𝓝 1) := by
  constructor
  · intro h
    have hh := (h.div_const 2).const_sub 1
    rw [zero_div,sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun n => (variation_affinity (P n) (Q n)).2) (fun n => affinity_le_one _ _)
  intro h
  have hh := ((h.pow 2).const_sub 1).const_mul 4
  rw [one_pow,sub_self,mul_zero] at hh
  exact tendsto_zero_of_square (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => sq_nonneg _) (fun n => (variation_affinity (P n) (Q n)).1))

theorem tendsto_sqrt_iff {x y : A → ℝ}
    (hx : ∀ᶠ n in l, 0 ≤ x n ∧ x n ≤ 1) (hy : ∀ᶠ n in l, 0 ≤ y n) :
    Tendsto (fun n => √(√(1-x n^2)) * exp (-(y n/4))) l (𝓝 1) ↔
    Tendsto x l (𝓝 0) ∧ Tendsto y l (𝓝 0) := by
  constructor
  · intro h
    have hu : ∀ᶠ n in l, √(√(1-x n^2)) ≤ 1 :=
      .of_forall fun n => sqrt_le_one.mpr (sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
    have hv : ∀ᶠ n in l, exp (-(y n/4)) ≤ 1 := by
      filter_upwards [hy] with n hn
      exact exp_le_one_iff.mpr (by linarith)
    constructor
    · have ht : Tendsto (fun n => √(√(1-x n^2))) l (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ hu
        filter_upwards [hv] with n hn
        exact mul_le_of_le_one_right (sqrt_nonneg _) hn
      have h₁ := ((ht.pow 2).pow 2).const_sub 1
      rw [one_pow,one_pow,sub_self] at h₁
      apply tendsto_zero_of_square
      refine h₁.congr' ?_
      filter_upwards [hx] with n hn
      simp only [sq_sqrt (sqrt_nonneg _),sq_sqrt (show 0 ≤ 1-x n^2 by nlinarith [hn.1,hn.2]),
        sub_sub_cancel]
    have ht : Tendsto (fun n => exp (-(y n/4))) l (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ hv
      filter_upwards [hu] with n hn
      exact mul_le_of_le_one_left (exp_pos _).le hn
    have h₁ := (ht.log one_ne_zero).mul_const (-4)
    rw [log_one,zero_mul] at h₁
    exact h₁.congr fun n => by rw [log_exp]; ring
  rintro ⟨h₁,h₂⟩
  simpa using ((((h₁.pow 2).const_sub 1).sqrt.sqrt).mul (h₂.div_const 4).neg.rexp)

end NonparametricBayes.WhiteNoise

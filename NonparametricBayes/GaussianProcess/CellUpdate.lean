/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.QuadraticExchange
public import NonparametricBayes.GaussianProcess.BasisExperiment
public import NonparametricBayes.GaussianProcess.DesignCount
public import NonparametricBayes.GaussianProcess.ReciprocalPartition

/-! # The actual Gaussian posterior after grouping duplicate observations
Rosa, arXiv:2512.20503v1, Theorem 1. The Gaussian observation variance is V, and every
observation inside a cell measures the same scalar coefficient.
A point outside the countable union has fixed regression value zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis

def reading (f : ℕ → ℝ) (x : ℝ) :=
  if h : ∃ j, x ∈ cell j then f h.choose else 0

theorem reading_eq {x : ℝ} {j : ℕ} (hx : x ∈ cell j) (f : ℕ → ℝ) :
    reading f x = f j := by
  have h : ∃ j, x ∈ cell j := ⟨_,hx⟩
  have he : h.choose = j := by
    by_contra hn
    exact disjoint_left.mp (cell_disjoint hn) h.choose_spec hx
  rw [reading,dite_eq_left h,he]

theorem measurable_reading (x : ℝ) : Measurable (fun f => reading f x) := by
  unfold reading
  split
  · exact measurable_pi_apply _
  exact measurable_const

theorem reading_unchanged_eq {x : ℝ} {j : ℕ} (hx : x ∉ cell j) (f : ℕ → ℝ) (u : ℝ) :
    reading (Function.update f j u) x = reading f x := by
  unfold reading
  split
  · rename_i h
    exact Function.update_of_ne (show h.choose ≠ j from
      fun he => hx (he ▸ h.choose_spec)) _ _
  rfl

variable {n : ℕ}

def total (x y : Draw n) (j : ℕ) := ∑ i, flag (cell j) (x i)*y i

def logWeight (V : ℝ) (x y : Draw n) (f : ℕ → ℝ) :=
  ∑ i, -(y i-reading f (x i))^2/(2*V)

theorem hits_nonneg (x : Draw n) (j : ℕ) : 0 ≤ hits (cell j) x := by
  apply Finset.sum_nonneg
  intro i _
  by_cases h : x i ∈ cell j <;> simp [flag,h]

theorem logWeight_sub_logWeight_eq (V : ℝ) (x y : Draw n) (j : ℕ) (f : ℕ → ℝ) (u : ℝ) :
    logWeight V x y (Function.update f j u)-logWeight V x y f =
      ((u-f j)*total x y j - hits (cell j) x * (u^2-(f j)^2)/2)/V := by
  unfold logWeight total hits
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,Finset.sum_div,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i ∈ cell j
  · rw [reading_eq hx,reading_eq hx,Function.update_self,flag,indicator_of_mem hx]
    ring
  rw [reading_unchanged_eq hx,flag,indicator_of_notMem hx]
  ring

theorem cell_update_eq {V : ℝ} (hv : 0 < V) (x y : Draw n) :
    weightedUpdate (law scale) (fun f => ENNReal.ofReal (exp (logWeight V x y f))) (law scale) =
      fitted V scale (fun j => hits (cell j) x) (total x y) := by
  refine gaussian_product_update_eq hv scale_pos (hits_nonneg x) ?_ ?_
      (logWeight_sub_logWeight_eq V x y)
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (((measurable_const.sub (measurable_reading (x i))).pow_const 2).neg.div_const _)
  intro f
  exact Finset.sum_nonpos fun i _ =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

end NonparametricBayes.RidgeRegression

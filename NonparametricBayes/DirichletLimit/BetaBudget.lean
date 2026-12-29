/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BetaLaplace
public import NonparametricBayes.DirichletLimit.PerturbExponential

/-! # A vanishing cost for exponential perturbations
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Two margins separate the prior and beta transform exponents.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

def price (n T M K c δ : ℝ) := T*((1+M)/√n)*K*exp c/δ

theorem exponent_budget_le {n T M c u : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hd : c*T^2 + T*((2*c+M)/√n) ≤ u)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    c*(T*√n*r+1)^2+T*√n*r*M ≤ c+u*n*r := by
  have he := mul_le_mul_of_nonneg_right hd (mul_nonneg hn.le hr.1)
  have hx : √n ≠ 0 := (sqrt_pos.mpr hn).ne'
  have hs : T*((2*c+M)/√n)*n = T*(2*c+M)*√n := by
    field_simp
    rw [sq_sqrt hn.le]
  rw [← mul_assoc,add_mul,hs] at he
  have hk : c*(T*√n*r+1)^2+T*√n*r*M =
      c+(c*T^2*n)*r^2+T*(2*c+M)*√n*r := by
    ring_nf
    rw [sq_sqrt hn.le]
    ring
  rw [hk]
  have hq := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith [hr.1,hr.2])
    (show 0 ≤ c*T^2*n by positivity)
  linarith

theorem price_nonneg {n T M K c δ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hδ : 0 < δ) : 0 ≤ price n T M K c δ := by
  unfold price
  positivity

theorem sqrt_mul_one_le_price {n T M K c u δ : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hd : c*T^2 + T*((2*c+M)/√n) ≤ u)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    T*√n*r*(1+M)*K*exp (c*(T*√n*r+1)^2+T*√n*r*M) ≤
      price n T M K c δ * exp ((u+δ)*n*r) := by
  have hr₀ := hr.1
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_budget_le hn hc hd hr))
    (by positivity : 0 ≤ T*√n*r*(1+M)*K)).trans ?_
  have hk : T*√n*r*(1+M)*K*exp (c+u*n*r) =
      price n T M K c δ * (δ*n*r) * exp (u*n*r) := by
    unfold price
    rw [exp_add]
    field_simp
    rw [sq_sqrt hn.le]
    ring
  rw [hk,add_mul,add_mul,exp_add]
  have hy : δ*n*r ≤ exp (δ*n*r) := by linarith [add_one_le_exp (δ*n*r)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
    (price_nonneg hT hM hK hδ)) (exp_pos _).le).trans_eq (by ring)

end NonparametricBayes.LaplaceTransform

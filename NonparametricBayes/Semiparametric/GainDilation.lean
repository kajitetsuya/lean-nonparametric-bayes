/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RandomFunctional

/-! # Variance growth under changes of precision
GV (2017), Theorem 12.17(iv), pp. 386–387. Control the difference between two positive precision levels by the variance mismatch at the reference level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def response (u x : ℝ) := x*u/(1+x*u)

theorem gain_eq_response (u : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    gain u (noise n) = response u n := by
  have h : 0 < (n:ℝ) := by positivity
  rw [gain_eq,noise,inv_pow,sq_sqrt h.le,response]
  have h₁ : 0 < (u:ℝ)+(n:ℝ)⁻¹ := by positivity
  have h₂ : 0 < 1+(n:ℝ)*u := by positivity
  field_simp
  ring

theorem response_positive {u x : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 < response u x := by
  unfold response
  positivity

theorem abs_response_le_response {u x y K : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 < y)
    (hk : 1 ≤ K) (hxy : x ≤ K*y) (hyx : y ≤ K*x) :
    |response u y - response u x| ≤ K*(response u x - response u x^2) := by
  have h₁ : 0 < 1+x*u := by positivity
  have h₂ : 0 < 1+y*u := by positivity
  have he : response u y - response u x = (y-x)*u/((1+y*u)*(1+x*u)) := by
    unfold response
    field_simp
    ring
  have hf : response u x - response u x^2 = x*u/(1+x*u)^2 := by
    unfold response
    field_simp
    ring
  have ha : |y-x| ≤ K*x := abs_le.mpr ⟨by nlinarith,by linarith⟩
  have hb : |y-x| ≤ K*y := abs_le.mpr ⟨by linarith,by nlinarith⟩
  have hc : |y-x| *(1+x*u) ≤ K*x*(1+y*u) := by
    nlinarith only [ha,mul_le_mul_of_nonneg_right hb (mul_nonneg hx.le hu)]
  rw [he,hf,abs_div,abs_mul,abs_of_nonneg hu,abs_of_pos (mul_pos h₂ h₁)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hc hu]

theorem one_div_two_le_response {u x : ℝ} (h : 1 ≤ x*u) : 1/2 ≤ response u x := by
  rw [response,le_div_iff₀ (by linarith : 0 < 1+x*u)]
  linarith

end NonparametricBayes.WhiteNoise

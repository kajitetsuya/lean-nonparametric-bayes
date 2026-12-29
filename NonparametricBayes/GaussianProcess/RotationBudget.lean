/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Probability.Distributions.Fernique

/-! # Discrete Gaussian rotations and an exponential budget
GV (2017), Theorem 11.20, pp. 319–320. An alternative to the
isoperimetric proof. The geometric weights remove the radial
drift of each step in a partition of a quarter circle.
-/
@[expose] public section
noncomputable section
open Real Finset
namespace NonparametricBayes

theorem le_exp_sum (m : ℕ) (u : ℕ → ℝ) (a : ℝ)
    (hu : m*a ≤ ∑ i ∈ range m, u i) :
    m*exp a ≤ ∑ i ∈ range m, exp (u i) := by
  have h : (m:ℝ) ≤ ∑ i ∈ range m, (u i-a+1) := by
    rw [sum_add_distrib,sum_sub_distrib]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    linarith
  refine (mul_le_mul_of_nonneg_right h (exp_pos a).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos a).le).trans
    (by rw [← exp_add,sub_add_cancel])

theorem rotation_telescope_eq (c : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, c^i*(c*g (i+1)-g i) = c^m*g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem one_le_cos_pow {h : ℝ} (hc : 0 ≤ cos h) (m : ℕ) :
    1 - m*(h^2/2) ≤ cos h ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hc)
    have hl := mul_le_mul_of_nonneg_left (cos_le_one h)
      (show 0 ≤ (m:ℝ)*(h^2/2) by positivity)
    linarith [one_sub_sq_div_two_le_cos (x := h)]

/-- The exponent exceeds one fifth the squared separation,
uniformly over an arbitrary finite upper threshold. -/
theorem exists_rotation_budget {M T : ℝ} (hm : 0 < M) (ht : 0 ≤ T) :
    ∃ (m : ℕ) (h : ℝ), 0 < m ∧ 0 ≤ h ∧ h ≤ π/2 ∧ m*h = π/2 ∧
      M^2/5 + (2*M/5)^2*π^2/8 ≤ (2*M/5)*((cos h)^m*(M+T)-T) := by
  have hp : π^2 < 10 := by nlinarith [pi_lt_d2,pi_pos]
  let a := M^2/5 + (2*M/5)^2*π^2/8
  have ha : a < (2*M/5)*M := by
    unfold a
    nlinarith [mul_lt_mul_of_pos_left hp (sq_pos_of_pos hm)]
  let b := (2*M/5)*(π^2/8)*(M+T)
  obtain ⟨m,h₁⟩ := exists_nat_gt (max (b/((2*M/5)*M-a)) 1)
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₁
  have hm' : 0 < (m:ℝ) := zero_lt_one.trans h₃
  let h := π/2/m
  have hz : 0 ≤ h := by unfold h; positivity
  have hu : h ≤ π/2 := div_le_self (by positivity) h₃.le
  refine ⟨m,h,by exact_mod_cast hm',hz,hu,mul_div_cancel₀ _ hm'.ne',?_⟩
  have hw := one_le_cos_pow (cos_nonneg_of_mem_Icc (show h ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos],hu⟩)) m
  have h₄ := (div_lt_iff₀ (sub_pos.mpr ha)).mp h₂
  have h₅ : b/m < (2*M/5)*M-a := (div_lt_iff₀ hm').mpr (by rw [mul_comm]; exact h₄)
  calc
    a ≤ (2*M/5)*M-b/m := by linarith
    _ = (2*M/5)*((1-m*(h^2/2))*(M+T)-T) := by unfold b h; field_simp; ring
    _ ≤ _ := by gcongr

end NonparametricBayes

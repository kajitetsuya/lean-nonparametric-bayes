/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletThickness

/-! # Exponential prior mass from a polynomial lower shape bound
GV (2017), Lemma G.13, p. 568, with the dimension condition separated
from the upper bound on the individual shapes.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

/-- Absorb a constant per coordinate into the logarithmic exponent. -/
theorem exists_power_floor_exponential {A c b M : ℝ} (ha : 0 < A) (hc : 0 < c)
    (hb : 0 ≤ b) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1/2),
      Real.exp (-C * k * Real.log (1/ε)) ≤
        (c * (A * ε^b) * (ε^2)^(M+1))^k := by
  let d := |Real.log (c*A)| / Real.log 2
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) h₂.le
  refine ⟨b + 2*(M+1) + d,by positivity,?_⟩
  intro k ε he
  have hp := he.1
  have hε : Real.log 2 ≤ Real.log (1/ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith [he.2]))
  have h₁ : -Real.log (c*A) ≤ d * Real.log (1/ε) := by
    calc
      _ ≤ |Real.log (c*A)| := neg_le_abs _
      _ = d * Real.log 2 := (div_mul_cancel₀ _ h₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hε hd
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp, Real.log_pow, ← mul_assoc c A, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hp,
    Real.log_rpow (by positivity), Real.log_pow]
  rw [one_div,Real.log_inv] at h₁ ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)]

/-- With positive shapes bounded by M and bounded below by A ε^b,
the shifted simplex neighborhood has exponential mass. No lower or upper
bound on the total shape is needed. The condition k ε ≤ 1 is explicit. -/
theorem exists_dirichlet_prior_mass {A b M : ℝ} (ha : 0 < A) (hb : 0 ≤ b) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] (a : I → ℝ≥0) (x : I → ℝ) {ε : ℝ},
      ε ∈ Ioc (0 : ℝ) (1/2) → Fintype.card I * ε ≤ 1 →
      (∀ i, A * ε^b ≤ a i) → (∀ i, (a i : ℝ) ≤ M) →
      (∀ i, 0 ≤ x i) → (∑ i, x i = 1) →
      ENNReal.ofReal (Real.exp (-C * Fintype.card I * Real.log (1/ε))) ≤
        dirichletLaw a (thickRegion x ε (ε^2)) := by
  obtain ⟨c,hc,h⟩ := dirichlet_thickness_uniform hm
  obtain ⟨C,hC,hp⟩ := exists_power_floor_exponential ha hc hb hm
  refine ⟨C,hC,?_⟩
  intro I _ a x ε he hk hl hu hx hs
  have he₀ := he.1
  have he₁ := he.2
  apply (ENNReal.ofReal_le_ofReal (hp (Fintype.card I) ε he)).trans
  exact h a x (by positivity) hl hu hx hs (by positivity) (by nlinarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hk he₀.le]) he₁

end NonparametricBayes

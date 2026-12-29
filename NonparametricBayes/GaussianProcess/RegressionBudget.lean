/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ScaleThickness

/-! # Statistical budgets for joint Gaussian contraction
GV (2017), Theorem 11.23, p. 323. It suffices that log(1/r)
is at most a constant times n r² when the scale prior has
a polynomial mass lower bound. All constants are uniform in n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes

theorem regression_gap {x y r b D : ℝ} {n : ℕ} (hr : 0 < r) (hb : 0 < b) (hD : 0 < D)
    (h : 64*b*√D*r < x+|y|) :
    1024*b^2*(D*(n*r^2)) ≤ n*x^2 ∨ 1024*b^2*(D*(n*r^2)) ≤ n*y^2 := by
  have he : 1024*b^2*(D*(n*r^2)) = n*(32*b*√D*r)^2 := by
    simp only [mul_pow,sq_sqrt hD.le]
    ring
  rw [he]
  rcases le_total (32*b*√D*r) x with hx|hx
  · exact Or.inl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
      (Nat.cast_nonneg _))
  have hy : 32*b*√D*r ≤ |y| := by linarith
  have he' := pow_le_pow_left₀ (by positivity) hy 2
  rw [sq_abs] at he'
  exact Or.inr (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsGaussian μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} {K : Kernel (E × ℝ) (Fin n → ℝ)} [IsMarkovKernel K]
    {R : Kernel (Fin n → ℝ) (E × ℝ)} [IsMarkovKernel R]
    {w : E} {s a b r L c p D : ℝ} {q : E → Fin n → ℝ}

theorem RegressionCosts.positive (h : RegressionCosts a b L p D) : 0 < D :=
  zero_lt_two.trans_le h.1

omit [IsProbabilityMeasure ν] in
theorem RegressionCosts.witness_le (h : RegressionCosts a b L p D)
    (hr : 0 < r) (hc : 0 < c) (hp : 0 ≤ p)
    (hl : -log r ≤ L*(n*r^2)) (ht : -log c ≤ n*r^2)
    (hm : ENNReal.ofReal (c*r^p) ≤ ν (Icc a b ∩ ball s r)) :
    ENNReal.ofReal (exp (-(D*(n*r^2)/2))) ≤ ν (Icc a b ∩ ball s r) :=
  (ENNReal.ofReal_le_ofReal
    (scale_witness_exponent_le hr (by positivity) hc hp ht hl h.2.2.1)).trans hm

theorem RegressionCosts.geometry (h : RegressionCosts a b L p D) (n : ℕ) (r : ℝ) :
    n*r^2 ≤ D*(n*r^2)/2 ∧ 5*scaleCost a b*(n*r^2) ≤ D*(n*r^2) ∧
      40*(n*r^2) ≤ a^2*(D*(n*r^2)) := by
  have ht : 0 ≤ n*r^2 := by positivity
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h.1 ht],
    mul_le_mul_of_nonneg_right h.2.2.2.1 ht,
    by rw [← mul_assoc (a^2)]; exact mul_le_mul_of_nonneg_right h.2.2.2.2 ht⟩

theorem IsPosterior.regression_budget_le (hR : IsPosterior (μ.prod ν) K R)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    (ha : 0 < a) (hs : s ∈ Icc a b) (hν : ν (Icc a b)ᶜ = 0)
    (hq : ∀ x y, designSum (q x) (q y) = n*(dist x y)^2)
    (hk : ∀ x : E × ℝ, x.2 ∈ Icc a b → K x = fixedRegressionLaw (q x.1) x.2)
    (h : RegressionCosts a b L p D) (hr : 0 < r) (hr' : r ≤ 1) (hn : 0 < n*r^2)
    (hφ : gaussianConcentration μ w r ≤ n*r^2)
    (hc' : 0 < c) (hp : 0 ≤ p)
    (hl : -log r ≤ L*(n*r^2)) (ht : -log c ≤ n*r^2) (hb : log (2*b+1) ≤ n*r^2)
    (hm : ENNReal.ofReal (c*r^p) ≤ ν (Icc a b ∩ ball s r)) :
    (∫⁻ y, R y {x | 64*b*√D*r < dist w x.1 + |s-x.2|} ∂fixedRegressionLaw (q w) s) ≤
      quadraticError (D*(n*r^2)) := by
  have hb' := ha.trans_le (hs.1.trans hs.2)
  obtain ⟨h₁,h₂,h₃⟩ := h.geometry n r
  exact hR.regression_far_le hc hw ha hs hν hq hk hr (mul_pos h.positive hn)
    (hφ.trans h₁) (h.witness_le hr hc' hp hl ht hm) h₂
    (binCount_le_exp hb'.le hr hr' hn.le hb hl h.2.1) h₃
    (measurableSet_lt measurable_const (by fun_prop))
    (fun x hx => regression_gap hr hb' h.positive hx)

theorem IsPosterior.le_regression_budget (hR : IsPosterior (μ.prod ν) K R)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    (ha : 0 < a) (hs : s ∈ Icc a b)
    (hq : ∀ x y, designSum (q x) (q y) = n*(dist x y)^2)
    (hk : ∀ x : E × ℝ, x.2 ∈ Icc a b → K x = fixedRegressionLaw (q x.1) x.2)
    (h : RegressionCosts a b L p D) (hr : 0 < r) (hn : 0 < n*r^2)
    (hφ : gaussianConcentration μ w r ≤ n*r^2)
    (hc' : 0 < c) (hp : 0 ≤ p)
    (hl : -log r ≤ L*(n*r^2)) (ht : -log c ≤ n*r^2)
    (hm : ENNReal.ofReal (c*r^p) ≤ ν (Icc a b ∩ ball s r))
    {δ : ℝ} (hδ : 0 < δ) (hψ : 4*D*(n*r^2) ≤ gaussianConcentration μ w δ) :
    (∫⁻ y, R y (ball w δ ×ˢ univ) ∂fixedRegressionLaw (q w) s) ≤
      quadraticError (D*(n*r^2)) := by
  obtain ⟨h₁,h₂,_⟩ := h.geometry n r
  rw [mul_assoc] at hψ
  exact hR.regression_rare_le hc hw ha hs hq hk hr (mul_pos h.positive hn)
    (hφ.trans h₁) (h.witness_le hr hc' hp hl ht hm) h₂ hδ hψ

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BetaBudget

/-! # The beta-averaged error budget
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Separate the prior multiplier from the empirical bootstrap.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ}
    {C c M T u δ : ℝ} {n : ℕ}

def priorFactor (G : X → ℝ) (n : ℕ) (T M : ℝ) (z : ProbabilityMeasure X × ℝ) :=
  multiplier (T*√n*z.2) M (atMeasure G z.1)

def betaFactor (a C c M T u δ : ℝ) (n : ℕ) (r : ℝ) :=
  price n T M (C/a) c δ * exp ((u+δ)*n*r)

def priorCost (a C c M T u δ : ℝ) (n : ℕ) :=
  price n T M (C/a) c δ * exp (a*cumulant (u+δ))

theorem measurable_priorFactor (hm : Measurable G) (n : ℕ) (T M : ℝ) :
    Measurable (priorFactor G n T M) := by
  have he : Measurable (fun z : ProbabilityMeasure X × ℝ => atMeasure G z.1) :=
    (measurable_atMeasure hm).comp measurable_fst
  unfold priorFactor multiplier
  fun_prop

theorem betaFactor_mean {a : ℝ} (ha : 0 < a) (hn : 0 < n)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hδ : 0 < δ) (hv : u+δ < 1) (c : ℝ) :
    Integrable (betaFactor a C c M T u δ n) (betaMeasure a n) ∧
    (∫ r, betaFactor a C c M T u δ n r ∂betaMeasure a n) ≤
      priorCost a C c M T u δ n := by
  have hn' : 0 < (n:ℝ) := by positivity
  refine ⟨(beta_integrable ha hn' ((u+δ)*n)).const_mul _,?_⟩
  rw [priorCost]
  unfold betaFactor
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_betaMeasure_le_exp_cumulant ha hn' (by positivity) hv)
    (price_nonneg hT hM (by positivity) hδ)

theorem priorFactor_mean (h : IsDirichletProcess α D) (ht : EnvelopeTail α G C c)
    (hm : Measurable G) (hp : ∀ x, 0 ≤ G x) (hn : 0 < n)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hd : c*T^2 + T*((2*c+M)/√n) ≤ u) :
    ∀ᵐ r ∂betaMeasure (α.real univ) n,
      Integrable (fun p => priorFactor G n T M (p,r)) D ∧
      (∫ p, priorFactor G n T M (p,r) ∂D) ≤ betaFactor (α.real univ) C c M T u δ n r := by
  filter_upwards [betaMeasure_support (α.real univ) n] with r hr
  have hs := mul_nonneg (show 0 ≤ T*√n by positivity) hr.1
  obtain ⟨hi,he⟩ := integrable_multiplier_and_integral_multiplier_le h ht hm hp hs hM
  exact ⟨hi,he.trans (sqrt_mul_one_le_price (by positivity : 0 < (n:ℝ)) hc hT hM
    (div_nonneg hC measureReal_nonneg) hδ hd hr)⟩

end NonparametricBayes.LaplaceTransform

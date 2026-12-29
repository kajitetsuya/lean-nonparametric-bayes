/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SafeProduct

/-! # Uniform risk from two clean exponential scores
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2, PDF pp. 7 and 11. The retained set,
weights, and loss event can depend on auxiliary randomness and
all observations. Only the original sample has a product law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

variable {X Ω Θ : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {ν : Measure Ω}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {n : ℕ} {x : Ω → Fin n → X} {J : Ω → Finset (Fin n)}
    {A : Ω → Set Θ} {W : Set Θ}
    {u v : X → Θ → ℝ} {L : Ω → Θ → ℝ} {t p : ℝ}

/-- The weight `exp (L θ)`. -/
def lossWeight (L : Θ → ℝ) (θ : Θ) := ENNReal.ofReal (exp (L θ))

omit [MeasurableSpace X] [MeasurableSpace Θ] in
theorem ofReal_exp_le_price (u : X → Θ → ℝ) (x : Fin n → X) (J : Finset (Fin n))
    (θ : Θ) {l : ℝ}
    (h : l+5*t+J.card*p ≤ ∑ i ∈ Jᶜ, u (x i) θ) :
    ENNReal.ofReal (exp l) ≤ price (5*t)*padded n p u x θ := by
  refine le_trans ?_ (mul_le_mul' le_rfl (ofReal_le_padded u x θ p J))
  rw [price,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem adaptive_scores_le (hx : MeasurePreserving x ν (sampleLaw P n))
    (hm : price t ≤ prior W) (hw : MeasurableSet W)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (h₁ : ∀ θ, (∫⁻ z, ENNReal.ofReal (exp (u z θ)) ∂P) ≤ 1)
    (h₂ : ∀ θ, (∫⁻ z, ENNReal.ofReal (exp (v z θ)) ∂P) ≤ 1)
    (hp : n*exp (-p) ≤ 1) (ha : ∀ ω, MeasurableSet (A ω))
    {S : Set (Fin n → X)} (hs : MeasurableSet S)
    (h : ∀ᵐ ω ∂ν, x ω ∈ S → Measurable (L ω) ∧ BddAbove (Set.range (L ω)) ∧
      (∀ θ ∈ W, -t ≤ L ω θ + ∑ i, v (x ω i) θ) ∧
      ∀ θ ∈ A ω, L ω θ+5*t+(J ω).card*p ≤ ∑ i ∈ (J ω)ᶜ, u (x ω i) θ) :
    (∫⁻ ω, weightedUpdate prior (lossWeight (L ω)) prior (A ω) ∂ν) ≤
      sampleLaw P n Sᶜ + price t*(ENNReal.ofReal (exp 1)+1) := by
  refine contaminated_mass_le hx (padded_measurable hu n p) (plain_measurable hv n)
    (fun θ => padded_mean_le hu θ (h₁ θ) hp) (fun θ => plain_mean_le hv θ n (h₂ θ))
    hs ha hw hm ?_
  filter_upwards [h] with ω hω hS
  obtain ⟨hl,⟨b,hb⟩,hg,hf⟩ := hω hS
  refine ⟨hl.exp.ennreal_ofReal,?_,?_,fun θ hθ => ofReal_exp_le_price u _ _ θ (hf θ hθ)⟩
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (exp b))
      (fun θ => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
        (hb (Set.mem_range_self θ))))) ?_
    simp
  intro θ hθ
  apply price_three_mul_le
  exact le_or_gt (-(3*t)) (L ω θ) |>.imp id fun h => by linarith [hg θ hθ]

end NonparametricBayes.RobustRegression

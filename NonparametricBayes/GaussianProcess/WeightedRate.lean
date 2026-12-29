/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CleanEvents

/-! # A clean-sample criterion for robust regression
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1–2. The retained-sum check depends on the loss.
The prior cost and the clean innovation event are common.
The update is evaluated directly at the supplied data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

attribute [local instance] isProbabilityMeasure_cleanLaw

variable {X Θ Ω : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {G : Measure X} [IsProbabilityMeasure G] {ν : Measure Ω}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {n : ℕ} {x y : Ω → Fin n → X × ℝ} {J : Ω → Finset (Fin n)}
    {A : Ω → Set Θ} {W : Set Θ} {w : ℝ → ℝ} {q : Θ → X → ℝ} {s : X → ℝ}
    {B F T h b t p : ℝ}

/-- A bound on the probability that some innovation exceeds `B`, plus the evidence error at level
`t`. -/
def robustError (n : ℕ) (B t : ℝ) :=
  ENNReal.ofReal (n*(2*exp (-(B^2/2))))+price t*(ENNReal.ofReal (exp 1)+1)

theorem weighted_rate_le (hx : MeasurePreserving x ν (sampleLaw (cleanLaw G) n))
    (hret : ∀ ω, retained s (x ω) (y ω) (J ω))
    (hs : Measurable s) (hq : Measurable (Function.uncurry q)) (hw : Measurable w)
    (h₀ : ∀ z, |s z| ≤ F)
    (hw₁ : ∀ z, w z ∈ Icc (0:ℝ) 1) (hw₂ : ∀ z, w z*z^2 ≤ T^2)
    (hb : ∀ z ξ, |ξ| ≤ B → |(w (s z+ξ)-w (s z))*ξ| ≤ b)
    (hB : 0 ≤ B) (hp : n*exp (-p) ≤ 1)
    (hW : MeasurableSet W) (hm : price t ≤ prior W) (hh : ∀ θ ∈ W, ∀ z, |q θ z-s z| ≤ h)
    (ht : ∀ ω, evidenceCost n (J ω).card T F h B b ≤ t)
    (ha : ∀ ω, MeasurableSet (A ω))
    {u : X × ℝ → Θ → ℝ} (hu : Measurable (Function.uncurry u))
    (hu₁ : ∀ θ, (∫⁻ z, ENNReal.ofReal (exp (u z θ)) ∂cleanLaw G) ≤ 1)
    (hu₂ : ∀ ω, x ω ∈ calm n B X → ∀ θ ∈ A ω,
      (∑ i ∈ (J ω)ᶜ, score (w (s (x ω i).1+(x ω i).2))
        (q θ (x ω i).1-s (x ω i).1) (x ω i).2)+5*t+(J ω).card*p ≤
        ∑ i ∈ (J ω)ᶜ, u (x ω i) θ) :
    (∫⁻ ω, weightedUpdate prior (lossWeight (energy w q (y ω))) prior (A ω) ∂ν) ≤ robustError n B t := by
  have hq' (θ) : Measurable (q θ) := hq.comp measurable_prodMk_left
  have hq'' (z) : Measurable (fun θ => q θ z) := hq.comp measurable_prodMk_right
  have hv : Measurable (Function.uncurry (backward w s q)) := by
    have hm : Measurable (fun z : (X × ℝ) × Θ => q z.2 z.1.1) :=
      hq.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    unfold Function.uncurry backward normalScore
    fun_prop
  have hv' (θ) : (∫⁻ z, ENNReal.ofReal (exp (backward w s q z θ)) ∂cleanLaw G) ≤ 1 :=
    (lintegral_cleanLaw_eq_one (G := G) (a := fun z => -(w (s z)*(q θ z-s z)))
      (((hw.comp hs).mul ((hq' θ).sub hs)).neg)).le
  have he (ω) := adjusted_update_eq (w := w) (q := q) (s := s)
    (x := x ω) (y := y ω) (J := J ω) prior
  simp_rw [← he]
  refine le_trans (adaptive_scores_le (J := J) hx hm hW hu hv hu₁ hv' hp ha
    (measurableSet_calm (B := B)) ?_) (add_le_add (calm_error_le G n hB) le_rfl)
  refine ae_of_all _ fun ω hz =>
    ⟨adjusted_measurable hq'',bddAbove_range_adjusted (fun z => (hw₁ z).1),?_,?_⟩
  · intro θ hθ
    exact neg_le_adjusted (hret ω) hw₁ hw₂ h₀ hz (fun i => hb _ _ (hz i)) (hh θ hθ) (ht ω)
  intro θ hθ
  have hl : (∑ i ∈ J ω, penalty (w (y ω i).2) (q θ (y ω i).1) (y ω i).2) ≤ 0 :=
    Finset.sum_nonpos fun _ _ => penalty_nonpos (hw₁ _).1 _ _
  rw [adjusted_eq (hret ω)]
  linarith [hu₂ ω hz θ hθ]

end NonparametricBayes.RobustRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.WeightedRate

/-! # Adaptive inlier contraction with a positive curvature gap
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorem 2, pp. 11–12. The condition is imposed at the true
response, with weight variations controlled only on the clean
innovation window. The inlier set is allowed to depend on the noise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

attribute [local instance] isProbabilityMeasure_cleanLaw

def forward {X Θ : Type*} (w : ℝ → ℝ) (s : X → ℝ) (q : Θ → X → ℝ)
    (z : X × ℝ) (θ : Θ) := normalScore (w (s z.1)*(q θ z.1-s z.1)) z.2

variable {X Θ Ω : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ω]
    {G : Measure X} [IsProbabilityMeasure G] {ν : Measure Ω}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {n : ℕ} {x y : Ω → Fin n → X × ℝ} {J : Ω → Finset (Fin n)}
    {A : Ω → Set Θ} {W : Set Θ} {w : ℝ → ℝ} {q : Θ → X → ℝ} {s : X → ℝ}
    {B F T h b t p c : ℝ}

/-- The sum of squared regression errors over the uncorrupted indices. -/
def inlierSum (s : X → ℝ) (q : Θ → X → ℝ) (z : Fin n → X × ℝ)
    (J : Finset (Fin n)) (θ : Θ) := ∑ i ∈ Jᶜ, (q θ (z i).1-s (z i).1)^2

theorem inlier_rate_le (hx : MeasurePreserving x ν (sampleLaw (cleanLaw G) n))
    (hret : ∀ ω, retained s (x ω) (y ω) (J ω))
    (hs : Measurable s) (hq : Measurable (Function.uncurry q)) (hw : Measurable w)
    (h₀ : ∀ z, |s z| ≤ F)
    (hw₁ : ∀ z, w z ∈ Icc (0:ℝ) 1) (hw₂ : ∀ z, w z*z^2 ≤ T^2)
    (hb : ∀ z ξ, |ξ| ≤ B → |(w (s z+ξ)-w (s z))*ξ| ≤ b)
    (hc : 0 < c) (hgap : ∀ z, c ≤ w (s z)*(1-w (s z)))
    (hvar : ∀ z ξ, |ξ| ≤ B → |w (s z+ξ)-w (s z)| ≤ c/4)
    (hB : 0 ≤ B) (hp : n*exp (-p) ≤ 1)
    (hW : MeasurableSet W) (hm : price t ≤ prior W) (hh : ∀ θ ∈ W, ∀ z, |q θ z-s z| ≤ h)
    (ht : ∀ ω, evidenceCost n (J ω).card T F h B b ≤ t)
    (ha : ∀ ω, MeasurableSet (A ω))
    (hA : ∀ ω, ∀ θ ∈ A ω, 5*t+(J ω).card*p+n*(2*b^2/c) ≤
      c/4*inlierSum s q (x ω) (J ω) θ) :
    (∫⁻ ω, weightedUpdate prior (lossWeight (energy w q (y ω))) prior (A ω) ∂ν) ≤ robustError n B t := by
  have hu : Measurable (Function.uncurry (forward w s q)) := by
    have hm : Measurable (fun z : (X × ℝ) × Θ => q z.2 z.1.1) :=
      hq.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    unfold Function.uncurry forward normalScore
    fun_prop
  refine weighted_rate_le hx hret hs hq hw h₀ hw₁ hw₂ hb hB hp hW hm hh ht ha hu ?_ ?_
  · intro θ
    have hq' : Measurable (q θ) := hq.comp measurable_prodMk_left
    exact (lintegral_cleanLaw_eq_one (G := G) (a := fun z => w (s z)*(q θ z-s z))
      ((hw.comp hs).mul (hq'.sub hs))).le
  intro ω hz θ hθ
  have he := Finset.sum_le_sum (s := (J ω)ᶜ)
    (fun i _ => score_add_sq_le_normalScore (d := q θ (x ω i).1-s (x ω i).1) hc
      (hgap (x ω i).1) (hvar (x ω i).1 _ (hz i)) (hb (x ω i).1 _ (hz i)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul] at he
  have hr := hA ω θ hθ
  unfold inlierSum at hr
  have hl : (((J ω)ᶜ).card:ℝ) ≤ n :=
    by exact_mod_cast (Finset.card_le_univ (J ω)ᶜ).trans_eq (Fintype.card_fin n)
  unfold forward
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*b^2/c)]

end NonparametricBayes.RobustRegression

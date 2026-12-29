/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.InlierRate

/-! # Rényi contraction for the hard weight
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorem 1. The information threshold is a one-observation
negative log Hellinger transform. It prices the whole retained
sample, without replacing that transform by a squared norm.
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
    {A W : Set Θ} {q : Θ → X → ℝ} {s : X → ℝ}
    {B F T h t p a r : ℝ}

def paid (a r : ℝ) (s : X → ℝ) (q : Θ → X → ℝ) (A : Set Θ) (z : X × ℝ) (θ : Θ) :=
  if θ ∈ A then r+score a (q θ z.1-s z.1) z.2 else 0

theorem trimmed_posterior_risk_le (hx : MeasurePreserving x ν (sampleLaw (cleanLaw G) n))
    (hret : ∀ ω, retained s (x ω) (y ω) (J ω))
    (hs : Measurable s) (hq : Measurable (Function.uncurry q))
    (h₀ : ∀ z, |s z| ≤ F) (hl : a ∈ Icc (0:ℝ) 1)
    (hT : 0 < T) (hB : 0 ≤ B) (hcap : F+B ≤ T) (hp : n*exp (-p) ≤ 1)
    (hW : MeasurableSet W) (hm : price t ≤ prior W) (hh : ∀ θ ∈ W, ∀ z, |q θ z-s z| ≤ h)
    (ht : ∀ ω, evidenceCost n (J ω).card T F h B 0 ≤ t)
    (ha : MeasurableSet A)
    (hA : ∀ θ ∈ A, transform G s (q θ) a ≤ price r)
    (hr : ∀ ω, 5*t+(J ω).card*p ≤ ((J ω)ᶜ).card*r) :
    (∫⁻ ω, weightedUpdate prior (lossWeight (energy (hard a T) q (y ω))) prior A ∂ν) ≤
      robustError n B t := by
  have hflat (z : X) (ξ : ℝ) (hξ : |ξ| ≤ B) : hard a T (s z+ξ) = a :=
    hard_eq a hT ((abs_add_le _ _).trans ((add_le_add (h₀ z) hξ).trans hcap))
  have hvar (z : X) (ξ : ℝ) (hξ : |ξ| ≤ B) :
      |(hard a T (s z+ξ)-hard a T (s z))*ξ| ≤ 0 := by
    rw [hflat z ξ hξ,hard_eq a hT ((h₀ z).trans (by linarith))]
    simp
  have hu : Measurable (Function.uncurry (paid a r s q A)) := by
    have hm : Measurable (fun z : (X × ℝ) × Θ => q z.2 z.1.1) :=
      hq.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    unfold Function.uncurry paid score
    exact Measurable.ite (measurable_snd ha) (by fun_prop) measurable_const
  refine weighted_rate_le (A := fun _ => A) hx hret hs hq (by unfold hard;fun_prop) h₀
    (fun z => ⟨(hard_bounds hl hT z).1.1,(hard_bounds hl hT z).1.2.trans hl.2⟩)
    (fun z => (hard_bounds hl hT z).2.trans (mul_le_of_le_one_left (sq_nonneg _) hl.2))
    hvar hB hp hW hm hh ht (fun _ => ha) hu ?_ ?_
  · intro θ
    by_cases hθ : θ ∈ A
    · simp only [paid,ite_eq_left hθ,exp_add r,ENNReal.ofReal_mul (exp_pos r).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (hA θ hθ)).trans_eq ?_
      rw [price,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_neg_cancel,exp_zero,
        ENNReal.ofReal_one]
    simp [paid,hθ]
  intro ω hz θ hθ
  have he := Finset.sum_congr (rfl : (J ω)ᶜ = (J ω)ᶜ)
    (fun i _ => congrArg (fun w => score w (q θ (x ω i).1-s (x ω i).1) (x ω i).2)
      (hflat (x ω i).1 _ (hz i)))
  simp only [paid,ite_eq_left hθ,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith [hr ω]

end NonparametricBayes.RobustRegression

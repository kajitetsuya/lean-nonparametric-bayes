/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalGaussian

/-! # Uniform Gaussian moments with no upper bound on information
GV (2017), Theorems 12.8–9, pp. 371–376. The same moment controls the localization tail and the log distortion.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {s I c L G : ℝ}

def momentBudget (c L : ℝ) :=
  exp (c/8+L^2/(4*c)) * ∫ z, exp (z^2/4) ∂gaussianReal 0 1

theorem budget_nonneg (c L : ℝ) : 0 ≤ momentBudget c L :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)

theorem target_moment (hc : 0 < c) (hI : c ≤ I) (hG : |G| ≤ L) (hs : 0 < s) (θ : ℝ) :
    Integrable (fun t => exp (c/8*weight θ s t)) (target θ s I G) ∧
    (∫ t, exp (c/8*weight θ s t) ∂target θ s I G) ≤ momentBudget c L := by
  let f := fun z => location θ s I G + spread s I*z
  let g := fun t => exp (c/8*weight θ s t)
  let B := exp (c/8+L^2/(4*c))
  have hf : Measurable f := by unfold f;fun_prop
  have hg : Measurable g := by unfold g weight;fun_prop
  have he (z) : g (f z) ≤ B*exp (z^2/4) := by
    unfold g B f
    rw [← exp_add]
    exact exp_le_exp.mpr (quadratic_cap_le hc hI hG hs θ z)
  have hu := integrable_exp_sq_div.const_mul B
  have hi : Integrable (g ∘ f) (gaussianReal 0 1) := by
    refine hu.mono' (hg.comp hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ (g ∘ f) z from (exp_pos _).le)]
    exact he z
  have hm : (gaussianReal 0 1).map f = target θ s I G := map_location_eq_target _ _ _ _
  change Integrable g (target θ s I G) ∧ (∫ t, g t ∂target θ s I G) ≤ momentBudget c L
  rw [← hm,integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hg.aestronglyMeasurable]
  refine ⟨hi,(integral_mono hi hu he).trans_eq ?_⟩
  rw [integral_const_mul]
  rfl

theorem measureReal_target_le_momentBudget (hc : 0 < c) (hI : c ≤ I) (hG : |G| ≤ L) (hs : 0 < s)
    (θ : ℝ)
    {B : Set ℝ} {r : ℝ} (hr : ∀ t ∉ B, r ≤ weight θ s t) :
    (target θ s I G).real Bᶜ ≤ momentBudget c L / exp (c/8*r) := by
  obtain ⟨hi,he⟩ := target_moment hc hI hG hs θ
  let f := fun t => exp (c/8*weight θ s t)
  let A := {t | exp (c/8*r) ≤ f t}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by unfold f weight;fun_prop)
  have hh : Bᶜ ⊆ A := fun t ht => exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hr t ht) (by positivity))
  have hl : (∫ _ in A, exp (c/8*r) ∂target θ s I G) ≤ ∫ t in A, f t ∂target θ s I G :=
    setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hA fun _ h => h
  rw [setIntegral_const,smul_eq_mul] at hl
  exact (measureReal_mono hh).trans ((le_div_iff₀ (exp_pos _)).mpr
    (hl.trans ((setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)).trans he)))

end NonparametricBayes.LocalAsymptoticNormality

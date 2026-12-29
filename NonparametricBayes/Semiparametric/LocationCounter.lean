/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocationFibers

/-! # The missing scale and the one-sided remainder are independent defects
GV (2017), Theorems 12.8 and 12.9, pp. 371–376. Each positive scale s includes the case s = √n. Mathlib uses the L¹ convention for total variation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

theorem unscaledKernel_centering_counterexample :
    (∀ s : ℝ, 0 < s → IsPosterior prior (gaussianObservation (var s 1)) (exactPosterior s) ∧
      (nullLaw s).map (fun y => s*y) = prior ∧
      (∀ y θ : ℝ, log (gaussianPDFReal θ (var s 1) y / gaussianPDFReal 0 (var s 1) y) =
        quadratic 0 s 1 (s*y) θ)) ∧
    Tendsto (fun s => ∫⁻ y, exactPosterior s y (window s)ᶜ ∂nullLaw s) atTop (𝓝 0) ∧
    Tendsto (fun s => meanTV (nullLaw s) (exactPosterior s) (unscaledKernel s)) atTop (𝓝 2) ∧
    Tendsto (fun s => meanTV (nullLaw s) (exactPosterior s)
      (comparison 0 s 1 (show Measurable (fun y : ℝ => s*y) by fun_prop))) atTop (𝓝 0) :=
  ⟨fun _ hs => ⟨exactPosterior_posterior hs,score_law_eq hs,fun _ _ => exact_expansion_eq hs _ _⟩,
    tendsto_window_mass,tendsto_meanTV_unscaledKernel,tendsto_right_mean⟩

theorem unscaledKernel_centering_counterexample_sqrt :
    (∀ n : ℕ, 0 < n → IsPosterior prior (gaussianObservation (var √n 1)) (exactPosterior √n) ∧
      (var √n 1:ℝ) = (n:ℝ)⁻¹ ∧ (nullLaw √n).map (fun y => √n*y) = prior) ∧
    Tendsto (fun n : ℕ => meanTV (nullLaw √n) (exactPosterior √n) (unscaledKernel √n)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => meanTV (nullLaw √n) (exactPosterior √n)
      (comparison 0 √n 1 (show Measurable (fun y : ℝ => √n*y) by fun_prop))) atTop (𝓝 0) := by
  have hl := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨fun n hn => ⟨exactPosterior_posterior (by positivity),?_,score_law_eq (by positivity)⟩,
    tendsto_meanTV_unscaledKernel.comp hl,tendsto_right_mean.comp hl⟩
  rw [variance_eq one_pos,sq_sqrt (by positivity),mul_one]

theorem remainder_counterexample (s : ℝ) (hs : 0 < s) :
    (∀ y θ : ℝ, log (gaussianPDFReal θ (var s 1) y/gaussianPDFReal 0 (var s 1) y) =
      quadratic 0 s (1/2) (s*y) θ - (s*θ)^2/4) ∧
    (⨆ θ : window s, (-(s*(θ:ℝ))^2/4)/(1+(s*(θ:ℝ))^2)) = (0:ℝ) ∧
    1/25 ≤ meanTV (nullLaw s) (exactPosterior s)
      (comparison 0 s (1/2) (show Measurable (fun y : ℝ => s*y) by fun_prop)) :=
  ⟨fun _ _ => signed_eq hs _ _,signed_sup_eq_zero _ _ (zero_mem_window hs),
    one_div_le_meanTV _ hs (fun y => location 0 s (1/2) (s*y)) (by unfold location;fun_prop)⟩

end NonparametricBayes.LocalAsymptoticNormality

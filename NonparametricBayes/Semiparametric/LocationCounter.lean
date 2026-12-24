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

theorem printed_centering_counterexample :
    (∀ s : ℝ, 0 < s → IsPosterior prior (gaussianObservation (var s 1)) (actual s) ∧
      (truth s).map (fun y => s*y) = prior ∧
      (∀ y θ : ℝ, log (gaussianPDFReal θ (var s 1) y / gaussianPDFReal 0 (var s 1) y) =
        quadratic 0 s 1 (s*y) θ)) ∧
    Tendsto (fun s => ∫⁻ y, actual s y (window s)ᶜ ∂truth s) atTop (𝓝 0) ∧
    Tendsto (fun s => meanTV (truth s) (actual s) (printed s)) atTop (𝓝 2) ∧
    Tendsto (fun s => meanTV (truth s) (actual s)
      (comparison 0 s 1 (show Measurable (fun y : ℝ => s*y) by fun_prop))) atTop (𝓝 0) :=
  ⟨fun _ hs => ⟨actual_posterior hs,score_law hs,fun _ _ => exact_expansion hs _ _⟩,
    window_mass_limit,printed_mean,right_mean⟩

theorem printed_centering_counterexample_sqrt :
    (∀ n : ℕ, 0 < n → IsPosterior prior (gaussianObservation (var √n 1)) (actual √n) ∧
      (var √n 1:ℝ) = (n:ℝ)⁻¹ ∧ (truth √n).map (fun y => √n*y) = prior) ∧
    Tendsto (fun n : ℕ => meanTV (truth √n) (actual √n) (printed √n)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => meanTV (truth √n) (actual √n)
      (comparison 0 √n 1 (show Measurable (fun y : ℝ => √n*y) by fun_prop))) atTop (𝓝 0) := by
  have hl := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨fun n hn => ⟨actual_posterior (by positivity),?_,score_law (by positivity)⟩,
    printed_mean.comp hl,right_mean.comp hl⟩
  rw [variance_eq one_pos,sq_sqrt (by positivity),mul_one]

theorem printed_remainder_counterexample (s : ℝ) (hs : 0 < s) :
    (∀ y θ : ℝ, log (gaussianPDFReal θ (var s 1) y/gaussianPDFReal 0 (var s 1) y) =
      quadratic 0 s (1/2) (s*y) θ - (s*θ)^2/4) ∧
    (⨆ θ : window s, (-(s*(θ:ℝ))^2/4)/(1+(s*(θ:ℝ))^2)) = (0:ℝ) ∧
    1/25 ≤ meanTV (truth s) (actual s)
      (comparison 0 s (1/2) (show Measurable (fun y : ℝ => s*y) by fun_prop)) :=
  ⟨fun _ _ => signed_expansion hs _ _,signed_sup _ _ (window_zero hs),
    signed_gap _ hs (fun y => location 0 s (1/2) (s*y)) (by unfold location;fun_prop)⟩

end NonparametricBayes.LocalAsymptoticNormality

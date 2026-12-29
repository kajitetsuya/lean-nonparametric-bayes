/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.TriangularPrior

/-! # Consistency and exact nominal mass with coverage tending to zero
The basic example uses variance n^(-3/4). Consistency and vanishing coverage hold throughout a larger family and for every finite posterior version. Gaussian update as in GV (2017), p. 383.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

open scoped Topology

def failure (r t p : ℝ) :=
  ∃ z : ℝ, 0 < z ∧
    (∀ (Q : ℕ → Kernel ℝ ℝ) [∀ n, IsFiniteKernel (Q n)],
      (∀ n, 0 < n → IsPosterior (gaussianReal 0 (priorVar r n)) (gaussianObservation (noiseVar n)) (Q n)) →
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => ∫⁻ y, Q n y {x | ε ≤ |x-t|} ∂gaussianReal t (noiseVar n))
          atTop (𝓝 0)) ∧
      (∀ n, 0 < n → ∀ᵐ y ∂gaussianReal t (noiseVar n),
        Q n y (credible (priorVar r n) (noiseVar n) z y) = ENNReal.ofReal p)) ∧
    (∀ y : ℕ → ℝ, Tendsto (fun n =>
      Metric.diam (credible (priorVar r n) (noiseVar n) z (y n))) atTop (𝓝 0)) ∧
    Tendsto (fun n => gaussianReal t (noiseVar n) (covers (priorVar r n) (noiseVar n) z t))
      atTop (𝓝 0)

theorem triangular_posterior (r : ℝ) {n : ℕ} (hn : 0 < n) :
    IsPosterior (gaussianReal 0 (priorVar r n)) (gaussianObservation (noiseVar n))
      (gaussianPosterior 0 (priorVar r n) (noiseVar n)) :=
  scalar_posterior _ _ (noiseVar_pos hn)

theorem power_failure {r t p : ℝ} (hr : r ∈ Ioo (1/2:ℝ) 1) (ht : t ≠ 0)
    (hp : p ∈ Ioo (0:ℝ) 1) : failure r t p := by
  obtain ⟨z,hz,he⟩ := exists_nominal_eq hp
  have hw : ∀ᶠ n in atTop, 0 < priorVar r n :=
    (eventually_gt_atTop 0).mono fun _ hn => priorVar_pos r hn
  have hv : ∀ᶠ n in atTop, 0 < noiseVar n :=
    (eventually_gt_atTop 0).mono fun _ hn => noiseVar_pos hn
  have ha := tendsto_shrinkage hw (tendsto_noiseVar_div_priorVar hr.2)
  refine ⟨z,hz,?_,fun y => tendsto_diam_credible hz.le y ha tendsto_noiseVar,
    coverage_failure ht z hw hv (tendsto_noiseVar_div_priorVar hr.2) (tendsto_factor hr.1)⟩
  intro Q _ hQ
  refine ⟨fun _ hε => expected_consistency t ha tendsto_noiseVar hv
    (Q := Q) (eventually_atTop.2 ⟨1,fun n hn => hQ n hn⟩) hε,?_⟩
  intro n hn
  rw [← he]
  exact ae_measure_credible_eq_nominal t z (priorVar_pos r hn) (noiseVar_pos hn) (hQ n hn)

theorem consistency_without_coverage {t p : ℝ} (ht : t ≠ 0) (hp : p ∈ Ioo (0:ℝ) 1) :
    failure (3/4) t p :=
  power_failure (by constructor <;> norm_num) ht hp

end NonparametricBayes.CredibleInterval

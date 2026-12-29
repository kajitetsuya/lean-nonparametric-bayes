/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RegularBoundary

/-! # The Gaussian boundary example as a sequence of experiments
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20. The score is standard normal and the local log likelihood is exactly quadratic. On the local sampling scale the square has vanishing shift.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

theorem log_gaussianPDFReal_variance_eq {s : ℝ} (hs : 0 < s) (y x : ℝ) :
    log (gaussianPDFReal x (variance s) y/gaussianPDFReal 0 (variance s) y) =
      s*x*(s*y) - (s*x)^2/2 := by
  have he : (variance s:ℝ) = (s⁻¹)^2 := rfl
  have hp : 0 < √(2*π*(variance s:ℝ)) := by rw [he];positivity
  rw [gaussianPDFReal,gaussianPDFReal,mul_div_mul_left _ _ (inv_pos.mpr hp).ne',
    ← exp_sub,log_exp,he]
  field_simp
  ring

theorem square_failure {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a δ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    let P := fun n => gaussianReal 0 (variance (s n))
    let K := fun n => squarePosterior (s n) a
    let m := fun n y => inverseCDF (K n y) (1/2)
    shapeLimit (outerLimit atTop P) (fun d => K d.1 d.2)
      (fun d => s d.1) (fun _ => a) (fun _ => 0) 0 ∧
    Tendsto (fun n => law (P n) ((scaled_measurable (s n) 0).comp (measurable_const (a := (0:ℝ)))))
      atTop (𝓝 (centered 0)) ∧
    Tendsto (fun d : Σ _ : ℕ, ℝ => scaled (s d.1) 0 (m d.1 d.2))
      (outerLimit atTop P) (𝓝 0) ∧
    Tendsto (fun n => (P n).real {y | 0 ∈ region (K n y) a (m n y) (δ/2) (1-δ/2)})
      atTop (𝓝 0) := by
  intro P K m
  have hu : Tendsto (fun d : Σ _ : ℕ, ℝ => s d.1) (outerLimit atTop P) atTop :=
    hs.comp (tendsto_outer_row atTop P)
  have h₁ := shapeLimit_squarePosterior (fun d : Σ _ : ℕ, ℝ => s d.1) (fun d => d.2) hu ha.1
  have h₂ := tendsto_scaled (fun d : Σ _ : ℕ, ℝ => s d.1) (fun d => d.2) hu ha.1
  refine ⟨h₁,?_,h₂,?_⟩
  · simp_rw [law_eq_centered]
    exact tendsto_const_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  rw [show {y | 0 ∈ region (K n y) a (m n y) (δ/2) (1-δ/2)} = ∅ from
    eq_empty_of_forall_notMem
      (fun y => zero_notMem_region_squarePosterior hn ha hδ y),measureReal_empty]

end NonparametricBayes.FractionalPosterior

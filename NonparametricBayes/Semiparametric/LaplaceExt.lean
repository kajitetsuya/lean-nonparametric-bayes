/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceCluster

/-! # Identifying probability measures with finite transforms
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. The analytic uniqueness theorem applies after establishing integrability on the real line.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

variable {P Q : ProbabilityMeasure ℝ} {t : ℝ}

theorem integrable_laplace (h : laplace P t ≠ ⊤) :
    Integrable (fun x => exp (t*x)) (P : Measure ℝ) := by
  refine ⟨by fun_prop,?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (exp_pos _).le)).mpr
    (lt_top_iff_ne_top.mpr h)

theorem toReal_laplace_eq_mgf (h : laplace P t ≠ ⊤) :
    (laplace P t).toReal = mgf id (P : Measure ℝ) t := by
  unfold laplace expo
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_laplace h)
    (ae_of_all _ fun _ => (exp_pos _).le),ENNReal.toReal_ofReal
      (integral_nonneg fun _ => (exp_pos _).le)]
  rfl

theorem laplace_ext (hf : ∀ t, laplace Q t ≠ ⊤)
    (he : ∀ t, laplace Q t = laplace P t) : Q = P := by
  have hh : mgf id (Q : Measure ℝ) = mgf id (P : Measure ℝ) := by
    funext t
    have hp : laplace P t ≠ ⊤ := (he t) ▸ hf t
    rw [← toReal_laplace_eq_mgf (hf t),← toReal_laplace_eq_mgf hp,he t]
  have hu : integrableExpSet id (Q : Measure ℝ) = univ :=
    eq_univ_of_forall fun t => integrable_laplace (hf t)
  apply Subtype.ext
  change (Q : Measure ℝ) = (P : Measure ℝ)
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf hh (show z.re ∈ interior (integrableExpSet id (Q : Measure ℝ))
    by rw [hu,interior_univ];exact mem_univ _)

/-- The centered normal law with variance `v`. -/
def centered (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v,inferInstance⟩

theorem gaussian_transform_eq (v : ℝ≥0) (t : ℝ) :
    laplace (centered v) t = ENNReal.ofReal (exp ((v:ℝ)*t^2/2)) := by
  change (∫⁻ x, ENNReal.ofReal (exp (t*x)) ∂gaussianReal 0 v) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (ae_of_all _ fun _ => (exp_pos _).le)]
  change ENNReal.ofReal (mgf id (gaussianReal 0 v) t) = _
  rw [mgf_id_gaussianReal]
  simp

end NonparametricBayes.FractionalPosterior

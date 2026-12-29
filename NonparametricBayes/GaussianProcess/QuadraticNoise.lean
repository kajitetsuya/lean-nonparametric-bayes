/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalLog
public import NonparametricBayes.GaussianProcess.NormalFourth

/-! # Gaussian linear and quadratic fluctuations
GV (2017), Lemma 2.7(iii), pp. 20–21. The arbitrary deterministic
shift is retained to distinguish conditional and unconditional centering.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace NonparametricBayes

theorem quadraticNoise_integrable (a b : ℝ) (v : ℝ≥0) :
    Integrable (quadraticNoise a b v) (gaussianReal 0 v) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
    simpa using normal_pow_integrable 0 v 1
  exact (((normal_pow_integrable 0 v 2).sub (integrable_const (v:ℝ))).const_mul a).add
    (h1.const_mul b)

theorem quadraticNoise_integral (a b : ℝ) (v : ℝ≥0) :
    (∫ x, quadraticNoise a b v x ∂gaussianReal 0 v) = 0 := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
    simpa using normal_pow_integrable 0 v 1
  have h2 : Integrable (fun x : ℝ => x^2 - v) (gaussianReal 0 v) :=
    (normal_pow_integrable 0 v 2).sub (integrable_const _)
  unfold quadraticNoise
  rw [integral_add (h2.const_mul a) (h1.const_mul b),integral_const_mul,integral_const_mul,
    integral_sub (normal_pow_integrable 0 v 2) (integrable_const _),normal_second_eq]
  simp

theorem quadraticNoise_second (a b d : ℝ) (v : ℝ≥0) :
    Integrable (fun x => (d + quadraticNoise a b v x)^2) (gaussianReal 0 v) ∧
    (∫ x, (d + quadraticNoise a b v x)^2 ∂gaussianReal 0 v) =
      d^2 + b^2*v + 2*a^2*(v:ℝ)^2 := by
  let P := gaussianReal 0 v
  let f := fun x : ℝ => a^2*x^4
  let g := fun x : ℝ => (2*a*b)*x^3
  let r := fun x : ℝ => (b^2 + 2*a*(d-a*v))*x^2
  let s := fun x : ℝ => (2*b*(d-a*v))*x
  let c := (d-a*v)^2
  have he : (fun x => (d + quadraticNoise a b v x)^2) =
      fun x => f x + g x + (r x + s x) + c := by
    funext x
    unfold f g r s c quadraticNoise
    ring
  have hf : Integrable f P := (normal_pow_integrable 0 v 4).const_mul _
  have hg : Integrable g P := (normal_pow_integrable 0 v 3).const_mul _
  have hr : Integrable r P := (normal_pow_integrable 0 v 2).const_mul _
  have h1 : Integrable (fun x : ℝ => x) P := by simpa [P] using normal_pow_integrable 0 v 1
  have hs : Integrable s P := h1.const_mul _
  have hi : Integrable (fun x => f x + g x + (r x + s x)) P := (hf.add hg).add (hr.add hs)
  have hij : Integrable (fun x => f x + g x) P := hf.add hg
  have hrs : Integrable (fun x => r x + s x) P := hr.add hs
  rw [he]
  refine ⟨hi.add (integrable_const c),?_⟩
  unfold P at *
  rw [integral_add hi (integrable_const c),integral_add hij hrs,integral_add hf hg,
    integral_add hr hs,integral_const,probReal_univ,one_smul]
  unfold f g r s c
  rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    normal_fourth_eq,normal_third_eq_zero,normal_second_eq,integral_id_gaussianReal]
  ring

theorem integrable_gaussianReal_and_integral_gaussianReal_eq (m : ℝ) (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 v)) :
    Integrable (fun x => f (x-m)) (gaussianReal m v) ∧
    (∫ x, f (x-m) ∂gaussianReal m v) = ∫ x, f x ∂gaussianReal 0 v := by
  have he : (gaussianReal m v).map (fun x => x-m) = gaussianReal 0 v := by
    rw [gaussianReal_map_sub_const,sub_self]
  rw [← he] at hi ⊢
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hi,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).symm⟩

end NonparametricBayes

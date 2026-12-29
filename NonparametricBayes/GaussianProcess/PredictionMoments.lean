/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DeleteSolve
public import NonparametricBayes.Series.SequenceRisk

/-! # The exact expected square of a Gaussian prediction
Rosa, arXiv:2512.20503v1, Theorem 1. The posterior is Gaussian but the response errors
need only be centered, pairwise uncorrelated, and square integrable.
All quantities are conditional on one fixed design.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open Matrix

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : I → Ω → ℝ} {v : I → ℝ}

def scoreNoise (ξ : I → Ω → ℝ) (w : I → ℝ) (x : Ω) := ∑ i, w i*ξ i x

omit [DecidableEq I] [IsProbabilityMeasure P] in
theorem score_first (hi : ∀ i, Integrable (ξ i) P) (h : ∀ i, (∫ x, ξ i x ∂P) = 0) (w : I → ℝ) :
    Integrable (scoreNoise ξ w) P ∧ (∫ x, scoreNoise ξ w x ∂P) = 0 := by
  have ht (i : I) (_ : i ∈ Finset.univ) := (hi i).const_mul (w i)
  refine ⟨integrable_finsetSum _ ht,?_⟩
  unfold scoreNoise
  rw [integral_finsetSum _ ht]
  simp [integral_const_mul,h]

omit [IsProbabilityMeasure P] in
theorem score_second (hi : ∀ i j, Integrable (fun x => ξ i x*ξ j x) P)
    (h : ∀ i j, (∫ x, ξ i x*ξ j x ∂P) = if i = j then v i else 0) (w : I → ℝ) :
    Integrable (fun x => scoreNoise ξ w x ^ 2) P ∧
      (∫ x, scoreNoise ξ w x ^ 2 ∂P) = ∑ i, w i ^ 2 * v i := by
  have he (x) : scoreNoise ξ w x ^ 2 =
      ∑ i, ∑ j, (w i*w j)*(ξ i x*ξ j x) := by
    rw [sq,scoreNoise,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ht (i j : I) (_ : j ∈ Finset.univ) := (hi i j).const_mul (w i*w j)
  have hu (i : I) (_ : i ∈ Finset.univ) := integrable_finsetSum _ (ht i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hu,?_⟩
  rw [integral_finsetSum _ hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (ht i)]
  simp [integral_const_mul,h,mul_ite,sq]

theorem averaged_square_eq {d : ℝ} {c : ℝ≥0} {f : Ω → ℝ}
    (hi : Integrable f P) (h₂ : Integrable (fun x => f x ^ 2) P)
    (h : (∫ x, f x ∂P) = 0) (m : ℝ) :
    (∫⁻ x, ∫⁻ z, ENNReal.ofReal ((z-m)^2) ∂gaussianReal (m-d+f x) c ∂P) =
      ENNReal.ofReal (d^2 + (∫ x, f x ^ 2 ∂P) + c) := by
  have he (x) : (∫⁻ z, ENNReal.ofReal ((z-m)^2) ∂gaussianReal (m-d+f x) c) =
      ENNReal.ofReal ((f x-d)^2+(c:ℝ)) := by
    have ht := normal_affine_mse_eq (m-d+f x) (f x-d) 1 c
    have hh (z : ℝ) : f x-d+1*(z-(m-d+f x)) = z-m := by ring
    simp_rw [hh] at ht
    simpa only [one_pow,one_mul] using ht
  have hx : Integrable (fun x => (f x-d)^2) P := by
    simp_rw [sub_sq]
    exact (h₂.sub ((hi.const_mul 2).mul_const d)).add (integrable_const _)
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (fun x => (f x-d)^2+(c:ℝ)) P from hx.add (integrable_const _))
    (ae_of_all _ fun _ => by positivity),integral_add hx (integrable_const _),integral_const,
    probReal_univ,one_smul]
  congr 1
  simp_rw [sub_sq]
  rw [integral_add (show Integrable (fun x => f x^2-2*f x*d) P from
    h₂.sub ((hi.const_mul 2).mul_const d)) (integrable_const _),
    integral_sub h₂ ((hi.const_mul 2).mul_const d),integral_const,probReal_univ,one_smul,
    integral_mul_const,integral_const_mul,h]
  ring

end NonparametricBayes.RidgeRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CellKernel
public import NonparametricBayes.PolyaTree.NormalContrasts

/-! # Averaging the fitted mean under heteroscedastic noise
Rosa, arXiv:2512.20503v1, Theorem 1. The total from all repetitions of one cell is
Gaussian, including when that cell receives no observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis

variable {n : ℕ}

theorem normal_selector_eq (b : Fin n → ℝ≥0) (a : Fin n → ℝ) :
    (Measure.pi (fun i => gaussianReal 0 (b i))).map (fun y => ∑ i, a i*y i) =
      gaussianReal 0 (∑ i, (a i)^2*(b i:ℝ)).toNNReal := by
  let P := Measure.pi (fun i => gaussianReal 0 (b i))
  have hi : iIndepFun (fun i (x : Draw n) => a i*x i) P :=
    iIndepFun_pi (μ := fun i => gaussianReal 0 (b i)) (X := fun i x => a i*x)
      (by fun_prop)
  have hm (i : Fin n) : Measurable (fun x : Draw n => a i*x i) :=
    measurable_const.mul (measurable_pi_apply _)
  apply Measure.ext_of_charFun
  funext t
  rw [hi.charFun_map_fun_sum_eq_prod (fun i => (hm i).aemeasurable),Finset.prod_apply]
  have h (i : Fin n) :
      charFun (P.map (fun x => a i*x i)) t =
        Complex.exp (-((↑((a i)^2*(b i:ℝ)) : ℂ)*t^2/2)) := by
    rw [charFun_map_mul_comp (measurable_pi_apply i).aemeasurable]
    unfold P
    rw [(measurePreserving_eval _ i).map_eq,charFun_gaussianReal]
    push_cast
    congr 1
    ring
  simp_rw [h]
  rw [← Complex.exp_sum,charFun_gaussianReal,Real.coe_toNNReal _ (by positivity)]
  push_cast
  simp only [mul_zero,zero_mul,zero_sub,Finset.sum_neg_distrib,← Finset.sum_div,← Finset.sum_mul]

theorem map_posteriorMean_eq_gaussianReal_zero (x : Draw n) (j : ℕ) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (V : ℝ) :
    let c := hits (cell j) x
    (noises n r x).map (fun y => posteriorMean V (scale j) c (total x y j)) =
      gaussianReal 0 (c*r j/(c+V*scale j)^2).toNNReal := by
  intro c
  let D := c+V*scale j
  let b := fun i => (reading r (x i)).toNNReal
  let a := fun i => flag (cell j) (x i)/D
  have he : (fun y => posteriorMean V (scale j) c (total x y j)) =
      (fun y => ∑ i, a i*y i) := by
    funext y
    unfold posteriorMean total a D
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (div_mul_eq_mul_div _ _ _).symm
  have hu : ∑ i, (a i)^2*(b i:ℝ) = c*r j/D^2 := by
    unfold c hits
    rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i ∈ cell j
    · simp only [b,a,reading_eq h,Real.coe_toNNReal _ (hr j),flag,indicator_of_mem h]
      rw [div_pow,one_pow,div_mul_eq_mul_div]
    simp [a,flag,h]
  rw [he]
  exact (normal_selector_eq b a).trans (by rw [hu])

end NonparametricBayes.RidgeRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridObstruction
public import Mathlib.Probability.Independence.Integration

/-! # Covariance and active eigenvectors of the block processes
Nieman and Szabó, arXiv:2504.03321v1, PDF p. 6, (10)–(13).
All remaining eigenvalues are zero. The finite expansion and
the spectral cutoff use only the actual positive modes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_coeffLaw isProbabilityMeasure_design

variable {m : ℕ}

theorem integrable_coeffLaw_and_integral_coeffLaw_eq_ite (i j : Axis m) :
    Integrable (fun z => z i*z j) (coeffLaw (m := m) (fun _ => 1)) ∧
    (∫ z, z i*z j ∂coeffLaw (m := m) (fun _ => 1)) = if i = j then 1 else 0 := by
  let v := fun _ : Axis m => (1:ℝ≥0)
  have he (k) := measurePreserving_coefficient_eval v k
  by_cases hij : i = j
  · subst j
    simp only [← sq,ite_true]
    have h := integral_map (μ := coeffLaw v) (he i).measurable.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop)
    rw [(he i).map_eq,normal_second_eq] at h
    exact ⟨(he i).integrable_comp_of_integrable (normal_pow_integrable _ _ _),h.symm⟩
  have hi (k) : Integrable (fun z => z k) (coeffLaw v) :=
    (he k).integrable_comp_of_integrable IsGaussian.integrable_id
  have h := (iIndepFun_coeffLaw v).indepFun hij
  refine ⟨h.integrable_mul (hi i) (hi j),?_⟩
  have hu := h.integral_mul_eq_mul_integral (hi i).1 (hi j).1
  rw [coefficient_mean_eq_zero,coefficient_mean_eq_zero,zero_mul] at hu
  rw [ite_eq_right hij]
  exact hu

def spikeCovariance (S : Label m) (x y : Point) := ∑ i, basis S i x*basis S i y

theorem integral_coeffLaw_eq_spikeCovariance (S : Label m) (x y : Point) :
    (∫ z, signal S z x*signal S z y ∂coeffLaw (fun _ => 1)) = spikeCovariance S x y := by
  let g (i j : Axis m) (z : Coeff m) := z i*z j*(basis S i x*basis S j y)
  have he (z : Coeff m) : signal S z x*signal S z y = ∑ i, ∑ j, g i j z := by
    rw [signal,cellSeries,cellSeries,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold g basis;ring
  have hi (i j) : Integrable (g i j) (coeffLaw (fun _ => 1)) :=
    (integrable_coeffLaw_and_integral_coeffLaw_eq_ite i j).1.mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · unfold g
    rw [integral_mul_const,(integrable_coeffLaw_and_integral_coeffLaw_eq_ite i i).2,ite_eq_left rfl,
        one_mul]
  intro j _ hj
  unfold g
  rw [integral_mul_const,(integrable_coeffLaw_and_integral_coeffLaw_eq_ite i j).2,
      ite_eq_right (Ne.symm hj),zero_mul]

theorem integral_design_eq_basis (S : Label m) (x : Point) (j : Axis m) :
    (∫ y, spikeCovariance S x y * basis S j y ∂design) = basis S j x := by
  have hi (i) : Integrable (fun y => basis S i y * basis S j y) design := by
    by_cases he : i = j
    · subst j
      have ht : (fun y => basis S i y * basis S i y) =
          (site S i).indicator (fun _ => (√(weight m i))⁻¹ * (√(weight m i))⁻¹) := by
        ext y
        by_cases h : y ∈ site S i <;> simp [basis,cellVector,h]
      rw [ht]
      exact (integrable_const _).indicator ((disjointFrame_design S).1 i)
    have hz : (fun y => basis S i y * basis S j y) = 0 := by
      ext y
      by_cases h : y ∈ site S i
      · have hh : y ∉ site S j := fun h' => he ((disjointFrame_design S).2.2.2 _ _ _ h h')
        simp [basis,cellVector,hh]
      simp [basis,cellVector,h]
    rw [hz]
    exact integrable_zero _ _ _
  simp only [spikeCovariance,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp_rw [integral_const_mul,orthonormal_eq]
  simp

theorem cutoff_tail_eq_zero (n : ℕ) (S : Label (stage n)) (z : Coeff (stage n)) (x : Point)
    {D : ℝ} (h : dimension n ≤ D) :
    ∑ i, (if D < (index i:ℝ) then z i * basis S i x else 0) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt.mpr (le_trans ?_ h))
  unfold dimension
  exact_mod_cast index_le i

end NonparametricBayes.SpikeSlabGrid

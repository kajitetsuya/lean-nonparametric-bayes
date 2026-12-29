/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BallEnergy
public import NonparametricBayes.Semiparametric.OrderedSeries
public import Mathlib.Probability.Independence.InfinitePi

/-! # Independent centered quadratic forms for Gaussian scores
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equation (A.1), p. 35. An exact variance formula controls signed combinations of centered squares and linear terms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

def residue (a b : Seq) (i : ℕ) (z : Seq) := quadraticNoise (a i) (b i) 1 (z i)

theorem residue_measurable (a b : Seq) (i : ℕ) : Measurable (residue a b i) := by
  unfold residue quadraticNoise
  fun_prop

theorem iIndepFun_residue (a b : Seq) : iIndepFun (residue a b) (standard ℕ) :=
  iIndepFun_infinitePi (X := fun i => quadraticNoise (a i) (b i) 1)
    (by intro i;unfold quadraticNoise;fun_prop)

theorem integral_standard_eq_zero (a b : Seq) (i : ℕ) :
    (∫ z, residue a b i z ∂standard ℕ) = 0 := by
  have h := quadraticNoise_integral (a i) (b i) 1
  have ht : MeasurePreserving (fun z : Seq => z i) (standard ℕ) (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 1) i
  rw [← ht.map_eq,integral_map ht.measurable.aemeasurable
    (by unfold quadraticNoise;fun_prop)] at h
  exact h

theorem memLp_residue_and_variance_residue_eq (a b : Seq) (i : ℕ) :
    MemLp (residue a b i) 2 (standard ℕ) ∧
    ProbabilityTheory.variance (residue a b i) (standard ℕ) = b i^2+2*a i^2 := by
  obtain ⟨hi,he⟩ := quadraticNoise_second (a i) (b i) 0 1
  simp only [NNReal.coe_one,zero_add,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0)] at hi he
  have ht : MeasurePreserving (fun z : Seq => z i) (standard ℕ) (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 1) i
  rw [← ht.map_eq,integral_map ht.measurable.aemeasurable
    (by unfold quadraticNoise;fun_prop)] at he
  rw [variance_of_integral_eq_zero (residue_measurable _ _ _).aemeasurable
      (integral_standard_eq_zero _ _ _)]
  exact ⟨(memLp_two_iff_integrable_sq (residue_measurable _ _ _).aestronglyMeasurable).mpr
    (ht.integrable_comp_of_integrable hi),he⟩

def finiteResidue (a b : Seq) (N : ℕ) (z : Seq) := ∑ i ∈ Finset.range N, residue a b i z

theorem prefix_moment (a b : Seq) (N : ℕ) :
    Integrable (fun z => finiteResidue a b N z ^ 2) (standard ℕ) ∧
    (∫ z, finiteResidue a b N z ^ 2 ∂standard ℕ) =
      ∑ i ∈ Finset.range N, (b i^2+2*a i^2) := by
  have he : finiteResidue a b N = ∑ i ∈ Finset.range N, residue a b i := by
    funext z;simp [finiteResidue,Finset.sum_apply]
  have hp :=
      memLp_finsetSum' (Finset.range N) fun i _ => (memLp_residue_and_variance_residue_eq a b i).1
  have hz : (∫ z, (∑ i ∈ Finset.range N, residue a b i) z ∂standard ℕ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _
        (fun i _ => (memLp_residue_and_variance_residue_eq a b i).1.integrable (by norm_num))]
    simp [integral_standard_eq_zero]
  rw [he,← variance_of_integral_eq_zero hp.aemeasurable hz,IndepFun.variance_sum
    (fun i _ => (memLp_residue_and_variance_residue_eq a b i).1)
      (fun _ _ _ _ h => (iIndepFun_residue a b).indepFun h)]
  exact ⟨hp.integrable_sq,
      Finset.sum_congr rfl fun i _ => (memLp_residue_and_variance_residue_eq a b i).2⟩

end NonparametricBayes.AdaptiveCredibleBall

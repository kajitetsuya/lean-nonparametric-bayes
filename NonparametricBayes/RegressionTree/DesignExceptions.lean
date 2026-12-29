/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ParametricWindow
public import NonparametricBayes.GaussianProcess.RandomDesign

/-! # Fixed and random design failures at bounded information
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4, PDF pp. 27 and 35. The true functions are
constants, with unit variance. All fixed-design locations and all
random design laws give the same information comparison. The two
posterior procedures may be unrelated.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open InformationTheory Hellinger

theorem countable_setOf_succeeds {X : Type*} [MeasurableSpace X] (Q : ℝ → Measure X)
    [∀ u, IsProbabilityMeasure (Q u)] (hk : ∀ u v, kl (Q u) (Q v) = ENNReal.ofReal ((u-v)^2/2))
    {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)]
    (R : ∀ n, Kernel (Fin n → X) (Θ n)) [∀ n, IsMarkovKernel (R n)]
    (D : ∀ n, Θ n → ℝ → ℝ) (hd : ∀ n u, Measurable fun θ => D n θ u)
    (ht : ∀ n θ u v, |u-v| ≤ D n θ u + D n θ v) (p : ℝ) :
    {u | succeeds (fun n v => Measure.pi fun _ : Fin n => Q v) R D p u}.Countable := by
  refine countable_success _ R D hd ht (C := 1/2) (by norm_num) ?_ p
  intro n u v
  change kl (Measure.pi fun _ : Fin n => Q u) (Measure.pi fun _ : Fin n => Q v) ≤ _
  rw [kl_eq_sum]
  simp only [hk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

def fixed (n : ℕ) (u : ℝ) := Measure.pi (fun _ : Fin n => gaussianReal u 1)

theorem fixed_information_eq (u v : ℝ) : kl (gaussianReal u 1) (gaussianReal v 1) =
    ENNReal.ofReal ((u-v)^2/2) := by
  obtain ⟨h,he,_⟩ := exists_toReal_kl_eq_normalKL u v one_ne_zero one_ne_zero
  rw [← ENNReal.ofReal_toReal h.ne,he]
  simp [normalKL]

variable {X : Type*} [MeasurableSpace X] (G : Measure X) [IsProbabilityMeasure G]

def randomObs (u : ℝ) := regressionLaw G (measurable_const (a := u)) 1

theorem isProbabilityMeasure_randomObs (u : ℝ) : IsProbabilityMeasure (randomObs G u) :=
  isProbabilityMeasure_regressionLaw _ _

attribute [local instance] isProbabilityMeasure_randomObs

def random (n : ℕ) (u : ℝ) := Measure.pi (fun _ : Fin n => randomObs G u)

theorem random_information_eq (u v : ℝ) : kl (randomObs G u) (randomObs G v) =
    ENNReal.ofReal ((u-v)^2/2) := by
  obtain ⟨h,he⟩ :=
      finiteKL_regressionLaw_and_toReal_kl_eq_designError (G := G) (measurable_const (a := u))
    (measurable_const (a := v)) one_ne_zero one_ne_zero (integrable_const _)
  unfold randomObs
  rw [← ENNReal.ofReal_toReal h.ne,he]
  simp [designError]

theorem exists_simultaneous_obstruction {Θ Φ : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (Φ n)]
    (R : ∀ n, Kernel (Fin n → ℝ) (Θ n)) [∀ n, IsMarkovKernel (R n)]
    (S : ∀ n, Kernel (Fin n → X × ℝ) (Φ n)) [∀ n, IsMarkovKernel (S n)]
    (D : ∀ n, Θ n → ℝ → ℝ) (U : ∀ n, Φ n → ℝ → ℝ)
    (hd : ∀ n u, Measurable fun θ => D n θ u) (hu : ∀ n u, Measurable fun θ => U n θ u)
    (ht : ∀ n θ u v, |u-v| ≤ D n θ u + D n θ v)
    (hv : ∀ n θ u v, |u-v| ≤ U n θ u + U n θ v) (p : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, ¬succeeds fixed R D p u ∧ ¬succeeds (random G) S U p u := by
  have h₁ := countable_setOf_succeeds (fun u => gaussianReal u 1) fixed_information_eq R D hd ht p
  have h₂ := countable_setOf_succeeds (randomObs G) (random_information_eq G) S U hu hv p
  by_contra! h
  have hc : (Icc (0:ℝ) 1).Countable := (h₁.union h₂).mono (by
    intro u hu
    by_cases hh : succeeds fixed R D p u
    · exact Or.inl hh
    exact Or.inr (h u hu hh))
  have hz := hc.measure_zero (volume : Measure ℝ)
  rw [Real.volume_Icc] at hz
  norm_num at hz

end NonparametricBayes.RegressionTree

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitLaws

/-! # Likelihoods and joint probabilities of successful columns
GV (2017), Theorem 10.3, pp. 272–274. With n independent
rows, the likelihood for column i is two to the power n
on the event that all n entries of column i are true.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.BitModel

attribute [local instance] isProbabilityMeasure_fixedBit isProbabilityMeasure_law

def hit (n i : ℕ) := Set.pi (univ : Set (Fin n)) (fun _ => bit i)

theorem measurableSet_hit (n i : ℕ) : MeasurableSet (hit n i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_bit _

theorem half_power (n : ℕ) : (2:ℝ≥0∞)⁻¹ ^ n = (2^n)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_pow,inv_pow]

theorem hit_mass_eq (n i : ℕ) :
    sampleLaw base n (hit n i) = ((2:ℝ≥0∞)^n)⁻¹ := by
  rw [hit,sampleLaw,Measure.pi_pi]
  simp [measure_base_bit_eq_inv_two,half_power]

theorem hit_pair_eq (n : ℕ) {i j : ℕ} (h : i ≠ j) :
    sampleLaw base n (hit n i ∩ hit n j) = ((2:ℝ≥0∞)^n)⁻¹ * (2^n)⁻¹ := by
  rw [hit,hit,← Set.pi_inter_distrib,sampleLaw,Measure.pi_pi]
  simp [measure_base_bit_eq h,mul_pow,half_power]

theorem fixedBit_sample_eq (n i : ℕ) :
    sampleLaw (fixedBit i) n =
      (2:ℝ≥0∞)^n • (sampleLaw base n).restrict (hit n i) := by
  rw [hit,sampleLaw,sampleLaw,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  rw [smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [fixedBit,smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def observations (n : ℕ) : Kernel ℕ (Fin n → Point) where
  toFun i := sampleLaw (law i) n
  measurable' := measurable_of_countable _

theorem isMarkovKernel_observations (n : ℕ) : IsMarkovKernel (observations n) :=
  ⟨fun i => inferInstanceAs (IsProbabilityMeasure (sampleLaw (law i) n))⟩

theorem observations_zero (n : ℕ) : observations n 0 = sampleLaw base n := rfl

theorem observations_succ (n i : ℕ) :
    observations n (i+1) = (2:ℝ≥0∞)^n • (sampleLaw base n).restrict (hit n i) :=
  fixedBit_sample_eq n i

end NonparametricBayes.BitModel

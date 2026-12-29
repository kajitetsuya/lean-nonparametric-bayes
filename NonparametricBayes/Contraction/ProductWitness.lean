/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HigherEvidence
public import NonparametricBayes.Contraction.RemainingMass

/-! # Independent-array witnesses for off-sieve control
GV (2017), Theorem 8.23, p. 209, (8.28). Keep the joint information
budget explicit. In the average-moment formulation the reciprocal
constant is explicit, with no penalty at order two.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

theorem finiteKL_pi_and_toReal_kl_le {v : ℝ} (hv : 0 ≤ v)
    (h : (∑ i, kl (P i) (Q i)) ≤ ENNReal.ofReal v) :
    FiniteKL (Measure.pi P) (Measure.pi Q) ∧
    (kl (Measure.pi P) (Measure.pi Q)).toReal ≤ v := by
  rw [← kl_eq_sum] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hv)⟩

theorem exists_array_moment_witness {ε k : ℝ} (he : 0 < ε) (hk : 2 ≤ k)
    (hn : 0 < Fintype.card ι)
    (h : (∑ i, kl (P i) (Q i)) ≤ ENNReal.ofReal (Fintype.card ι * ε^2))
    (hf : ∀ i, FiniteKL (P i) (Q i))
    (hm : ENNReal.ofReal (productMomentConstant k) *
        (∑ i, centeredLogMoment (P i) (Q i) k (hf i)) ≤ ENNReal.ofReal (Fintype.card ι * ε^k)) :
    ∃ hu : FiniteKL (Measure.pi P) (Measure.pi Q),
      (kl (Measure.pi P) (Measure.pi Q)).toReal ≤ Fintype.card ι * ε^2 ∧
      centeredLogMoment (Measure.pi P) (Measure.pi Q) k hu ≤
        ENNReal.ofReal ((Real.sqrt (Fintype.card ι * ε^2))^k) := by
  have hn' : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
  obtain ⟨hu,hv⟩ := finiteKL_pi_and_toReal_kl_le (by positivity) h
  refine ⟨hu,hv,(centeredLogMoment_pi_le hk hf).trans ?_⟩
  rw [mul_left_comm]
  refine (mul_le_mul' le_rfl hm).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),iid_moment_algebra_eq hn' he,Real.sqrt_mul hn'.le,
    Real.sqrt_sq he.le]

end NonparametricBayes

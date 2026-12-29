/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Product
public import NonparametricBayes.Contraction.Independent

/-! # Joint information budgets from coordinate bounds (GV (2017), pp. 208–209, 523) -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

/-- Marginal evaluation preserves the extended variance of a measurable real function. -/
theorem evariance_pi_eq_evariance (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : ι) {f : X i → ℝ} (hf : Measurable f) :
    evariance (fun x => f (x i)) (Measure.pi P) = evariance f (P i) := by
  have he := measurePreserving_eval P i
  have hi : (∫ x, f (x i) ∂Measure.pi P) = ∫ y, f y ∂P i := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [evariance_eq_lintegral_ofReal, evariance_eq_lintegral_ofReal, hi]
  exact he.lintegral_comp (f := fun y => ENNReal.ofReal ((f y - ∫ z, f z ∂P i) ^ 2))
    (by fun_prop)

/-- GV Lemma B.8(vi), p. 523, with finite KL as the domain of centering.
Each variance may be infinite. -/
theorem centeredLogMoment_two_pi (h : ∀ i, FiniteKL (P i) (Q i)) :
    centeredLogMoment (Measure.pi P) (Measure.pi Q) 2 (finiteKL_pi h) =
      ∑ i, centeredLogMoment (P i) (Q i) 2 (h i) := by
  let F := fun i (x : ∀ j, X j) => llr (P i) (Q i) (x i)
  have hF : ∀ i, Measurable (F i) := fun i =>
    (measurable_llr _ _).comp (measurable_pi_apply i)
  have ind : iIndepFun F (Measure.pi P) :=
    iIndepFun_pi (μ := P) (X := fun i => llr (P i) (Q i))
      (fun i => (measurable_llr _ _).aemeasurable)
  have he : llr (Measure.pi P) (Measure.pi Q) =ᵐ[Measure.pi P] ∑ i, F i := by
    filter_upwards [llr_pi_ae_eq_sum (fun i => absolutelyContinuous_finiteKL (h i))] with x hx
    rw [Finset.sum_apply]
    exact hx
  rw [centeredLogMoment_two_eq, evariance_congr he,
    evariance_independent_sum hF (integrable_llr_eval h) (fun _ _ hij => ind.indepFun hij)]
  exact Finset.sum_congr rfl fun i _ => (evariance_pi_eq_evariance P i (measurable_llr _ _)).trans
    (centeredLogMoment_two_eq (h i)).symm

/-- Coordinate-wise two-budget conditions tensorize. Weak inequalities also work
for the empty product. GV (8.19), p. 207, and §8.3.1. -/
theorem exists_kl_le_sum {u v : ι → ℝ≥0∞}
    (h : ∀ i, InKLRegion (P i) (Q i) (u i) (v i)) :
    ∃ hf : FiniteKL (Measure.pi P) (Measure.pi Q),
      kl (Measure.pi P) (Measure.pi Q) ≤ ∑ i, u i ∧
      centeredLogMoment (Measure.pi P) (Measure.pi Q) 2 hf ≤ ∑ i, v i := by
  have hk : ∀ i, FiniteKL (P i) (Q i) := fun i => (h i).1.trans_le le_top
  refine ⟨finiteKL_pi hk, ?_, ?_⟩
  · rw [kl_eq_sum]
    exact Finset.sum_le_sum fun i _ => (h i).1.le
  · rw [centeredLogMoment_two_pi hk]
    exact Finset.sum_le_sum fun i _ => (h i).2.choose_spec.le

/-- Coordinate Hellinger and upper log-tail bounds suffice for a joint KL and
variance budget, with distinct cutoffs and allowances. GV (8.19) and Kaji Thm 2. -/
theorem exists_kl_le_sum_of_tail {c : ι → ℝ} {r t u v : ι → ℝ≥0∞}
    (hc : ∀ i, 1 < c i) (hh : ∀ i, hellingerSq (P i) (Q i) ≤ r i)
    (ht : ∀ i, tailLogMoment (P i) (Q i) (c i) 2 ≤ t i)
    (hu : ∀ i, ENNReal.ofReal (klUpperCoeff (c i)) * r i +
      ENNReal.ofReal (Real.log (c i))⁻¹ * t i < u i)
    (hv : ∀ i, ENNReal.ofReal (variationUpperCoeff (c i) 2) * r i + t i < v i) :
    ∃ hf : FiniteKL (Measure.pi P) (Measure.pi Q),
      kl (Measure.pi P) (Measure.pi Q) ≤ ∑ i, u i ∧
      centeredLogMoment (Measure.pi P) (Measure.pi Q) 2 hf ≤ ∑ i, v i :=
  exists_kl_le_sum fun i => inKLRegion_of_tail (hc i) (hh i) (ht i) (hu i) (hv i)

end NonparametricBayes

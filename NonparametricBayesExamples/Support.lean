/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ProductMoments

/-! # Direction of domination in GV (2017), Lemma B.8(v)–(vi), p. 523
A product of point laws against a heterogeneous alternative with positive
probability at every observed atom, but possibly positive mass elsewhere.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

/-- The point law has finite information relative to any candidate giving the
point positive mass. -/
theorem point_finiteKL {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : Measure X} [IsProbabilityMeasure Q] {x : X} (hx : Q {x} ≠ 0) :
    FiniteKL (Measure.dirac x) Q := by
  refine (finiteKL_iff _ _).mpr ⟨?_, integrable_dirac (by simp)⟩
  intro s hs
  have hn : x ∉ s := fun h => hx (measure_mono_null (singleton_subset_iff.mpr h) hs)
  simp [Measure.dirac_apply, hn]

/-- Direct evaluation of the information. No density version at a null atom is used. -/
theorem point_kl {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : Measure X} [IsProbabilityMeasure Q] {x : X} (hx : Q {x} ≠ 0) :
    (kl (Measure.dirac x) Q).toReal = -Real.log (Q {x}).toReal := by
  have he := Measure.setLIntegral_rnDeriv' (absolutelyContinuous_finiteKL (point_finiteKL hx))
    (measurableSet_singleton x)
  rw [Measure.restrict_singleton, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac, Measure.dirac_apply_of_mem (mem_singleton x)] at he
  have ht := measure_ne_top Q {x}
  have hr := congrArg (fun z => (Q {x})⁻¹ * z) he
  rw [← mul_assoc, ENNReal.inv_mul_cancel hx ht, one_mul, mul_one] at hr
  rw [kl_toReal_eq_integral_llr _ _ (point_finiteKL hx), integral_dirac, llr, hr,
    ENNReal.toReal_inv, Real.log_inv]

/-- The joint log ratio is constant under the truth even though the means add.
The alternative may place mass outside the truth support on every coordinate. -/
theorem point_product {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (Q : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (Q i)] (x : ∀ i, X i) (hx : ∀ i, Q i {x i} ≠ 0) :
    ∃ hf : FiniteKL (Measure.pi fun i => Measure.dirac (x i)) (Measure.pi Q),
      (kl (Measure.pi fun i => Measure.dirac (x i)) (Measure.pi Q)).toReal =
        ∑ i, -Real.log (Q i {x i}).toReal ∧
      centeredLogMoment (Measure.pi fun i => Measure.dirac (x i)) (Measure.pi Q) 2 hf = 0 := by
  have h := fun i => point_finiteKL (hx i)
  refine ⟨finiteKL_pi h, ?_, ?_⟩
  · rw [kl_eq_sum, ENNReal.toReal_sum (fun i _ => (h i).ne)]
    exact Finset.sum_congr rfl fun i _ => point_kl (hx i)
  rw [centeredLogMoment_two_pi h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [centeredLogMoment_two_eq, evariance_eq_lintegral_ofReal, lintegral_dirac, integral_dirac]
  simp

/-- In the reverse direction a single deficient atom makes joint KL infinite. -/
theorem reverse_point_product {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (Q i)] (x : ∀ i, X i)
    (j : ι) (hj : Q j {x j} < 1) :
    kl (Measure.pi Q) (Measure.pi fun i => Measure.dirac (x i)) = ∞ := by
  have hn : ¬ Q j ≪ Measure.dirac (x j) := by
    intro ha
    have hz : Q j ({x j}ᶜ) = 0 := ha (by simp)
    exact hj.ne ((prob_compl_eq_zero_iff (measurableSet_singleton _)).mp hz)
  exact top_unique ((InformationTheory.klDiv_of_not_ac hn).ge.trans
    (kl_le_pi Q (fun i => Measure.dirac (x i)) j))

end NonparametricBayes.Examples

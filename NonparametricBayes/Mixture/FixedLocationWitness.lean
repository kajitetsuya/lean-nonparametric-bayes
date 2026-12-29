/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.GaussianFloorKL
public import NonparametricBayes.Mixture.ThinExperiment

/-! # Positive prior mass of a bounded KL region
GV (2017), Theorems 8.35 and 9.9, pp. 219 and 241.
Every probability law on the space of mixing distributions
gives positive mass to a common tightness event. The variance
draw is independent in the concrete example.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem exists_measure_setOf_le_one_pos (D : Measure (ProbabilityMeasure ℝ))
    [IsProbabilityMeasure D] :
    ∃ r : ℝ, 0 < D {F | 1/2 ≤ (F : Measure ℝ).real (Icc (-r) r)} := by
  let S := fun n : ℕ => Icc (-(n:ℝ)) n
  have hm : Monotone S := fun _ _ h => Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h))
    (Nat.cast_le.mpr h)
  have he : (⋃ n, S n) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  let A := fun n : ℕ => {F : ProbabilityMeasure ℝ | 1/2 ≤ (F : Measure ℝ).real (S n)}
  have ha : (⋃ n, A n) = univ := by
    refine eq_univ_of_forall fun F => ?_
    have ht : Tendsto (fun n => (F : Measure ℝ).real (S n)) atTop
        (𝓝 ((F : Measure ℝ).real (⋃ n, S n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
    rw [he,probReal_univ] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  by_contra! h
  have hz : D (⋃ n, A n) = 0 := measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h n)
  rw [ha,measure_univ] at hz
  exact one_ne_zero hz

attribute [local instance] isProbabilityMeasure_thinProduct isProbabilityMeasure_thinModel
    isProbabilityMeasure_variancePrior

theorem BoundedSecond.exists_thin_witness {P : Measure ℝ} [IsProbabilityMeasure P]
    (hp : BoundedSecond P) :
    ∃ (W : Set MixingPair) (B : ℝ), MeasurableSet W ∧ 0 < thinProduct W ∧ 0 < B ∧
      ∀ θ ∈ W, FiniteKL P (thinModel θ) ∧ (kl P (thinModel θ)).toReal ≤ B := by
  obtain ⟨r,hr⟩ := exists_measure_setOf_le_one_pos (thinDirichlet : Measure _)
  let S := {F : ProbabilityMeasure ℝ | 1/2 ≤ (F : Measure ℝ).real (Icc (-r) r)}
  have hs : MeasurableSet S := measurableSet_le measurable_const
    (((Measure.measurable_coe measurableSet_Icc).comp measurable_subtypeVal).ennreal_toReal)
  obtain ⟨B,hB,h⟩ := hp.exists_uniform_kl (r := r) (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨S ×ˢ Ioo 1 2,B,hs.prod measurableSet_Ioo,?_,hB,?_⟩
  · rw [thinProduct,Measure.prod_prod]
    exact ENNReal.mul_pos hr.ne' (measure_variancePrior_Ioo_pos zero_lt_one one_lt_two).ne'
  intro θ hθ
  refine h θ.1 inferInstance hθ.1 (positiveVariance θ.2) ?_
  have hh : 0 < θ.2 := zero_lt_one.trans hθ.2.1
  rw [positiveVariance,ite_eq_left hh,Real.coe_toNNReal _ hh.le]
  exact ⟨hθ.2.1.le,hθ.2.2.le⟩

end NonparametricBayes

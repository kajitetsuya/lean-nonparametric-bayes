/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.SimpleTest
public import NonparametricBayes.Testing.ProductAffinity
public import NonparametricBayes.Contraction.Thickness

/-! # Separation of product alternatives (GV 2017, B.8, p. 523 and Appendix D) -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- Zero distance forces equality, including when supports were initially incomparable. -/
theorem eq_of_hellingerSq_zero {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : hellingerSq P Q = 0) : P = Q := by
  let R := P + Q
  have hp : P ≪ R := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hq : Q ≪ R := Measure.AbsolutelyContinuous.rfl.add_right' P
  rw [hellingerSq_reference hp hq, lintegral_eq_zero_iff (by fun_prop)] at h
  have he : P.rnDeriv R =ᵐ[R] Q.rnDeriv R := by
    filter_upwards [h, Measure.rnDeriv_ne_top P R, Measure.rnDeriv_ne_top Q R] with x hx ht hu
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    have hz := le_antisymm hx (sq_nonneg _)
    have hr := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    apply (ENNReal.toReal_eq_toReal_iff' ht hu).mp
    exact (Real.sq_sqrt ENNReal.toReal_nonneg).symm.trans
      ((congrArg (fun z : ℝ => z ^ 2) hr).trans (Real.sq_sqrt ENNReal.toReal_nonneg))
  exact (Measure.withDensity_rnDeriv_eq P R hp).symm.trans
    ((withDensity_congr_ae he).trans (Measure.withDensity_rnDeriv_eq Q R hq))

theorem affinity_lt_one {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P ≠ Q) : affinity P Q < 1 := by
  have ht : hellingerSq P Q ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  have hp := ENNReal.toReal_pos (show hellingerSq P Q ≠ 0 from fun hz =>
    h (eq_of_hellingerSq_zero hz)) ht
  exact sub_lt_self _ (half_pos hp)

/-- A finite cover by actual laws has testing cost determined by the sum of
coordinate Hellinger squares. No local ball tests are assumed. -/
theorem testable_product_laws {ι Θ I : Type*} [Fintype ι] [Fintype I]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (q : I → ∀ i, Measure (X i)) [∀ j i, IsProbabilityMeasure (q j i)]
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ}
    (hcover : ∀ θ ∈ A, ∃ j, K θ = Measure.pi (q j))
    {b : ℝ} (hsep : ∀ j, 2 * b ≤ ∑ i, (hellingerSq (P i) (q j i)).toReal) :
    Testable (Measure.pi P) K A (Fintype.card I * ENNReal.ofReal (Real.exp (-b)))
      (ENNReal.ofReal (Real.exp (-b))) := by
  refine testable_of_finite_laws _ (fun j => Measure.pi (q j)) hcover fun j => ?_
  exact (affinity_pi_le_exp P (q j)).trans (Real.exp_le_exp.mpr (by linarith [hsep j]))

/-- A positive mass fiber at the truth and a finite family of separated product
alternatives give exponential posterior rejection. Neither the parameter set
nor the observation spaces need to be finite. -/
theorem IsPosterior.risk_le_of_product_separation {ι Θ I : Type*} [Fintype ι] [Fintype I]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Θ]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (q : I → ∀ i, Measure (X i)) [∀ j i, IsProbabilityMeasure (q j i)]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ (∀ i, X i)} [IsMarkovKernel K]
    {R : Kernel (∀ i, X i) Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    {W A : Set Θ} (hW : MeasurableSet W) (hm : π W ≠ 0)
    (htruth : ∀ θ ∈ W, K θ = Measure.pi P)
    (ha : MeasurableSet A) (hcover : ∀ θ ∈ A, ∃ j, K θ = Measure.pi (q j))
    {b : ℝ} (hsep : ∀ j, 2 * b ≤ ∑ i, (hellingerSq (P i) (q j i)).toReal) :
    (∫⁻ x, R x A ∂Measure.pi P) ≤
      (Fintype.card I + (π W)⁻¹ * π A) * ENNReal.ofReal (Real.exp (-b)) := by
  refine (hR.risk_le_of_domination hm (measure_ne_top π W)
    (predictive_dominates_le_of_fiber hW htruth) ha (testable_product_laws P q hcover hsep)).trans
      ?_
  rw [add_mul, mul_assoc, mul_comm (π A)]

end NonparametricBayes

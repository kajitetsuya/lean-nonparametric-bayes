/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.PartitionRisk
public import NonparametricBayes.Testing.IID

/-! # Contraction on a countable union
GV (2017), Theorem 8.14, pp. 203–204. The common-witness argument
works for varying experiments. A fixed-multiple conclusion on the
covered region does not require control of its complement.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem contracts_partition {J I : Type*} [Countable I] {L : Filter J}
    {Θ X : J → Type*} [∀ j, MeasurableSpace (Θ j)] [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSpace.CountableOrCountablyGenerated (Θ j) (X j)]
    {P : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (P j)]
    {π : ∀ j, Measure (Θ j)} [∀ j, IsProbabilityMeasure (π j)]
    {K : ∀ j, Kernel (Θ j) (X j)} [∀ j, IsMarkovKernel (K j)]
    {R : ∀ j, Kernel (X j) (Θ j)} [∀ j, IsMarkovKernel (R j)]
    (hR : ∀ j, IsPosterior (π j) (K j) (R j)) {t : J → ℝ} (ht : Tendsto t L atTop)
    {C : ℝ} (hc : 0 ≤ C) (A W : ∀ j, Set (Θ j)) (ha : ∀ j, MeasurableSet (A j))
    (hw : ∀ᶠ j in L, MeasurableSet (W j) ∧ ENNReal.ofReal (Real.exp (-(C*t j))) ≤ π j (W j))
    (hm : ∀ᶠ j in L, ∀ θ ∈ W j, ∃ h : FiniteKL (P j) (K j θ),
      (kl (P j) (K j θ)).toReal ≤ t j ∧
      centeredLogMoment (P j) (K j θ) 2 h ≤ ENNReal.ofReal (t j))
    (U : ∀ j, I → Set (Θ j)) {N : J → I → ℝ≥0∞}
    (hu : ∀ᶠ j in L, (A j ⊆ ⋃ i, U j i) ∧ ∀ i, MeasurableSet (U j i) ∧ π j (U j i) ≤ N j i)
    (hs : ∀ᶠ j in L, (∑' i, (N j i * π j (U j i))^(1/2:ℝ)) ≤ ENNReal.ofReal (Real.exp (t j)))
    (htest : ∀ᶠ j in L, ∀ i, Testable (P j) (K j) (U j i)
      (N j i * ENNReal.ofReal (Real.exp (-(2*(C+4)*t j))))
      (ENNReal.ofReal (Real.exp (-(2*(C+4)*t j))))) :
    Rejects L P R A := by
  have he : Tendsto (fun j => ENNReal.ofReal (Real.exp (-t j))) L (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  have hd : Tendsto (fun j => ENNReal.ofReal (1/t j)) L (𝓝 0) := by
    simpa [Function.comp_def,one_div] using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp ht)
  have hl := (he.add hd).add he
  simp only [zero_add] at hl
  apply rejects_of_mean ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hw,hm,hu,hs,htest]
    with j hj hw' hm' hu' hs' ht'
  exact (hR j).risk_partition_moment_le (ha j) hw'.1 hj hc hw'.2 hm'
    (U j) (fun i => (hu'.2 i).1) hu'.1 (fun i => (hu'.2 i).2) ht' hs'

end NonparametricBayes

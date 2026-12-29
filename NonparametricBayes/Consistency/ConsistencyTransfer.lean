/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.ConsistencyModes
public import NonparametricBayes.Contraction.Rates
public import NonparametricBayes.Posterior.Posterior
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Couplings, posterior versions, and consistency
GV (2017), Definition 6.1 and discussion on pp. 123–126. The reference
for version equality is the external sampling law, which may be different
from the predictive law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {Θ I Ω : Type*} [MeasurableSpace Θ]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {P : ∀ i, Measure (X i)} {θ : Θ}

def kernelLaws (R : ∀ i, Kernel (X i) Θ) [∀ i, IsMarkovKernel (R i)]
    (i : I) (x : X i) : ProbabilityMeasure Θ := ⟨R i x,inferInstance⟩

theorem ae_kernelLaws_eq_kernelLaws {π : I → Measure Θ} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel Θ (X i)} [∀ i, IsFiniteKernel (K i)]
    {R S : ∀ i, Kernel (X i) Θ} [∀ i, IsMarkovKernel (R i)] [∀ i, IsMarkovKernel (S i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (X i) Θ]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i)) (hS : ∀ i, IsPosterior (π i) (K i) (S i))
    (hp : ∀ i, P i ≪ K i ∘ₘ π i) (i : I) :
    ∀ᵐ x ∂P i, kernelLaws R i x = kernelLaws S i x := by
  filter_upwards [(hR i).ae_eq (hS i) (hp i)] with x hx
  exact Subtype.ext hx

variable [TopologicalSpace Θ]

theorem consistency_of_version {L : Filter I} {R S : ∀ i, X i → ProbabilityMeasure Θ}
    (h : ConsistentInProbability L P R θ)
    (he : ∀ᶠ i in L, ∀ᵐ x ∂P i, R i x = S i x) : ConsistentInProbability L P S θ := by
  refine h.congr (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with i hi
  exact (ae_iff.mp hi).symm

/-- Only the chosen coupling needs to live on a common sample space. -/
theorem path_consistency_implies_probability [OpensMeasurableSpace Θ]
    [MeasurableSpace Ω] {π : Measure Ω} [IsFiniteMeasure π]
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] {Q : ∀ n, Measure (Y n)}
    {Z : ∀ n, Ω → Y n} {R : ∀ n, Kernel (Y n) Θ} [∀ n, IsMarkovKernel (R n)]
    (hz : ∀ n, MeasurePreserving (Z n) π (Q n))
    (h : ConsistentOnPaths atTop π Z (kernelLaws R) θ) :
    ConsistentInProbability atTop Q (kernelLaws R) θ := by
  intro U hU ε he
  obtain ⟨V,hv,ho,hθ⟩ := mem_nhds_iff.mp hU
  have hm := ho.measurableSet.compl
  let f := fun n ω => R n (Z n ω) Vᶜ
  have hf (n) : Measurable (f n) := ((R n).measurable_coe hm).comp (hz n).measurable
  have ht := tendsto_lintegral_of_dominated_convergence (μ := π) (F := f) (f := fun _ => 0)
    (fun _ => 1) hf (fun _ => .of_forall fun _ => prob_le_one)
    (by simp) (h.mono fun _ hω => hω V (ho.mem_nhds hθ))
  rw [lintegral_zero] at ht
  have hr : Rejects atTop Q R (fun _ => Vᶜ) :=
    rejects_of_mean (fun _ => hm) (ht.congr' (.of_forall fun n =>
      (hz n).lintegral_comp ((R n).measurable_coe hm)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hr (min ε 1) (lt_min he zero_lt_one)
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top)) (.of_forall fun _ => bot_le) ?_
  refine .of_forall fun n => measure_mono fun x hx => ?_
  exact (min_le_left ε 1).trans (le_trans hx (measure_mono (compl_subset_compl.mpr hv)))

end NonparametricBayes

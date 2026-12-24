/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixtureKL
public import NonparametricBayes.Variational.EntropyTransfer
public import NonparametricBayes.Dirichlet.ProcessUpdate

/-! # From parameter support to the induced prior on laws
GV (2017), Theorem 7.2, p. 167. Parameter-space neighborhoods
require no joint measurability in the index. When pushing the
prior forward we supply the measurability argument separately.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {X T Θ : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Θ]
    {P μ : Measure X} [IsProbabilityMeasure P] {π : Measure T}

theorem HasKLSupport.pushforward
    [MeasurableSpace.CountableOrCountablyGenerated (ProbabilityMeasure X) X]
    {Q : T → ProbabilityMeasure X} (h : HasKLSupport P (fun t => (Q t : Measure X)) π)
    (hm : Measurable Q) :
    HasKLSupport P (fun p : ProbabilityMeasure X => (p : Measure X)) (π.map Q) := by
  intro ε he
  obtain ⟨W,_,hp,hw⟩ := h ε he
  let A := {p : ProbabilityMeasure X | kl P (p : Measure X) < ENNReal.ofReal ε}
  have hk : Measurable (fun p : ProbabilityMeasure X => kl P (p : Measure X)) :=
    kernel_klDiv_measurable (Kernel.const (ProbabilityMeasure X) P) (sampleOnce X)
  have ha : MeasurableSet A := measurableSet_lt hk measurable_const
  refine ⟨A,ha,?_,fun _ hx => hx⟩
  rw [Measure.map_apply hm ha]
  exact hp.trans_le (measure_mono (fun t ht => hw t ht))

theorem componentLaw_measurable [SigmaFinite μ]
    {M : T → ProbabilityMeasure Θ} (hm : Measurable M)
    {w : T → X → Θ → ℝ}
    (hw : Measurable (fun z : (T × X) × Θ => w z.1.1 z.1.2 z.2))
    {Q : T → ProbabilityMeasure X}
    (hq : ∀ t, (Q t : Measure X) = μ.withDensity (componentIntegral M w t)) :
    Measurable Q := by
  let K := kernelOfRandomMeasure (fun z : T × X => M z.1) (hm.comp measurable_fst)
  have hg : Measurable (fun z : T × X => componentIntegral M w z.1 z.2) :=
    hw.ennreal_ofReal.lintegral_kernel_prod_right' (κ := K)
  have he : Measurable (fun t => (Q t : Measure X)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [hq,withDensity_apply _ hA]
    exact hg.lintegral_prod_right'
  exact he.subtype_mk

theorem HasKLSupport.mixture_pushforward [SigmaFinite μ]
    [MeasurableSpace.CountableOrCountablyGenerated (ProbabilityMeasure X) X]
    {M : T → ProbabilityMeasure Θ} (hm : Measurable M)
    {w : T → X → Θ → ℝ}
    (hw : Measurable (fun z : (T × X) × Θ => w z.1.1 z.1.2 z.2))
    {Q : T → ProbabilityMeasure X} (h : HasKLSupport P (fun t => (Q t : Measure X)) π)
    (hq : ∀ t, (Q t : Measure X) = μ.withDensity (componentIntegral M w t)) :
    HasKLSupport P (fun p : ProbabilityMeasure X => (p : Measure X)) (π.map Q) :=
  h.pushforward (componentLaw_measurable hm hw hq)

end NonparametricBayes

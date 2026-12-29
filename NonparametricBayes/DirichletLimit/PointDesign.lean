/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessCovariance
public import NonparametricBayes.DirichletLimit.PosteriorCenter

/-! # All evaluations of a one-point posterior agree simultaneously
GV (2017), Corollary 12.4, p. 365. No countability of the evaluation
class is needed. Both the prior and the true experiment can be
concentrated on a single point, with the correct posterior version.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : Measure X} [IsFiniteMeasure α] {Q : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure Q] {x : X}

theorem ae_point_posterior_eq (hq : IsDirichletProcess α Q) (ha : α {x}ᶜ = 0) :
    ∀ᵐ p : ProbabilityMeasure X ∂Q, (p : Measure X) = Measure.dirac x := by
  have hs := (measurableSet_singleton x).compl
  have hh := hq.mean_eq hs
  rw [ha,ENNReal.zero_div] at hh
  have hm : Measurable (fun p : ProbabilityMeasure X => (p : Measure X) {x}ᶜ) :=
    (Measure.measurable_coe hs).comp measurable_subtypeVal
  filter_upwards [(lintegral_eq_zero_iff hm).mp hh] with p hp
  change (p : Measure X) {x}ᶜ = 0 at hp
  ext S hS
  rw [Measure.dirac_apply' _ hS]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,Pi.one_apply]
    have he := measure_add_measure_compl hS (μ := (p : Measure X))
    rw [measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) hp,
      add_zero,measure_univ] at he
    exact he
  rw [indicator_of_notMem hx]
  refine measure_mono_null ?_ hp
  intro y hy h
  have he : y = x := mem_singleton_iff.mp h
  exact hx (he ▸ hy)

theorem ae_evaluation_constant_eq (hq : IsDirichletProcess α Q) (ha : α {x}ᶜ = 0) :
    ∀ᵐ p : ProbabilityMeasure X ∂Q, ∀ S : Set X, (p : Measure X).real S =
      ∫ q, (q : Measure X).real S ∂Q := by
  have h := ae_point_posterior_eq hq ha
  filter_upwards [h] with p hp
  intro S
  have he : (fun q : ProbabilityMeasure X => (q : Measure X).real S) =ᵐ[Q]
      fun _ => (Measure.dirac x).real S := h.mono fun _ hq => congrArg (fun m : Measure X => m.real S) hq
  rw [hp,integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem point_tails {I : Type*} [Nonempty I] (sets : I → Set X)
    (hq : IsDirichletProcess α Q) (ha : α {x}ᶜ = 0) (r : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let g := fun (p : ProbabilityMeasure X) i => (p : Measure X).real (sets i) -
      ∫ q, (q : Measure X).real (sets i) ∂Q
    Q {p | ε < r*(⨆ i, |g p i|)} = 0 ∧
      Q {p | ε < r*(⨆ i, g p i)} = 0 := by
  intro g
  have h := ae_evaluation_constant_eq hq ha
  have he (p : ProbabilityMeasure X)
      (hp : ∀ S : Set X, (p : Measure X).real S = ∫ q, (q : Measure X).real S ∂Q) :
      g p = fun _ => 0 := funext fun i => sub_eq_zero.mpr (hp (sets i))
  constructor
  · refine measure_mono_null ?_ (ae_iff.mp h)
    intro p hp hu
    simp [he p hu,hε.le.not_gt] at hp
  refine measure_mono_null ?_ (ae_iff.mp h)
  intro p hp hu
  simp [he p hu,hε.le.not_gt] at hp

end NonparametricBayes.BridgeLimit

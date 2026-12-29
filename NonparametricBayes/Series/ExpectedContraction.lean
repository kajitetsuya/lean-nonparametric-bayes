/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Rates

/-! # From sampling probability to expected posterior mass
GV (2017), Theorem 10.21, p. 291. For probability sampling
laws and posterior kernels, rejection implies vanishing mean
mass. This direction also works with arbitrary outer events.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]

theorem Rejects.tendsto_mean {A : ∀ i, Set (Θ i)} (h : Rejects l P R A) :
    Tendsto (fun i => ∫⁻ x, R i x (A i) ∂P i) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,?_⟩
  intro a ha
  obtain ⟨δ,hδ,hu⟩ := exists_between ha
  have ht := (tendsto_const_nhds (x := δ)).add (h δ hδ (hu.trans_le le_top))
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hu)] with i hi
  let S := {x | δ ≤ R i x (A i)}
  let B := toMeasurable (P i) S
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  have he (x) : R i x (A i) ≤ δ+B.indicator (1 : X i → ℝ≥0∞) x := by
    by_cases hx : δ ≤ R i x (A i)
    · have hb : x ∈ B := subset_toMeasurable _ S hx
      rw [indicator_of_mem hb,Pi.one_apply]
      exact prob_le_one.trans le_add_self
    exact (le_of_not_ge hx).trans le_self_add
  refine lt_of_le_of_lt ((lintegral_mono he).trans_eq ?_) hi
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_indicator_one hm,measure_toMeasurable]

theorem Contracts.tendsto_mean {d : ∀ i, Θ i → ℝ} {r : ι → ℝ}
    (h : Contracts l P R (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (r i)))
    (M : ι → ℝ) (hm : Tendsto M l atTop) :
    Tendsto (fun i => ∫⁻ x, R i x {θ | M i*r i < d i θ} ∂P i) l (𝓝 0) := by
  apply Rejects.tendsto_mean
  apply (h M hm).mono
  filter_upwards [hm.eventually (eventually_ge_atTop 0)] with i hi
  intro θ hθ
  have he := ENNReal.ofReal_le_ofReal (le_of_lt (show M i*r i < d i θ from hθ))
  rw [ENNReal.ofReal_mul hi] at he
  exact he

end NonparametricBayes

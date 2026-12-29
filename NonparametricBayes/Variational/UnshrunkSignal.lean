/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridApproximation

/-! # Selection leaves a standard normal coordinate at all large sample sizes
Nieman and Szabó, arXiv:2504.03321v1, Theorem 2, PDF p. 8.
The expectation of the selected posterior mass outside every
shrinking ball tends to one. No particular tie rule is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_pathComponent
    isProbabilityMeasure_nullSampling
  isProbabilityMeasure_comparator isProbabilityMeasure_hierarchy isProbabilityMeasure_componentPrior

theorem isProbabilityMeasure_proposal {m : ℕ} (n : ℕ) (S : Label m) :
    IsProbabilityMeasure (proposal n S) := isProbabilityMeasure_pathComponent _ _

attribute [local instance] isProbabilityMeasure_proposal

def outside (r : ℝ) := {f : Path | r < √(energy f)}

theorem measurableSet_outside (r : ℝ) : MeasurableSet (outside r) :=
  measurableSet_lt measurable_const measurable_energy.sqrt

theorem wide_tail_le {m n : ℕ} (S : Label m) (hs : proposalVariance n S none = 1)
    (r : ℝ) :
    gaussianReal 0 1 {u | r < |u|} ≤ proposal n S (outside r) := by
  have hm : Measurable (signal S) := (measurable_encode m).comp measurable_prodMk_left
  have he := (measurePreserving_coeffLaw_last (proposalVariance n S)).measure_preimage
    (show MeasurableSet {u : ℝ | r < |u|} from measurableSet_lt measurable_const
      (by fun_prop)).nullMeasurableSet
  rw [hs] at he
  rw [proposal,pathComponent_eq_map_signal,Measure.map_apply hm (measurableSet_outside _),← he]
  exact measure_mono fun z hz => lt_of_lt_of_le hz (spike_le_norm (S,z))

theorem tendsto_normal_tail_one {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => gaussianReal 0 1 {x | r n < |x|}) atTop (𝓝 1) := by
  let γ := gaussianReal 0 1
  let V (n : ℕ) := {x : ℝ | 1/((n:ℝ)+1) < |x|}
  have hv : Monotone V := by
    intro i j hij x hx
    change 1/((j:ℝ)+1) < |x|
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
      (by exact_mod_cast Nat.add_le_add_right hij 1)) hx
  have he : (⋃ n, V n) = ({0} : Set ℝ)ᶜ := by
    ext x
    rw [mem_iUnion,mem_compl_iff,mem_singleton_iff]
    constructor
    · rintro ⟨n,hn⟩
      exact abs_pos.mp (lt_trans (by positivity : 0 < 1/((n:ℝ)+1)) hn)
    intro hx
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (abs_pos.mpr hx))).exists
  have hu : (⨆ n, γ (V n)) = 1 := by
    rw [← hv.measure_iUnion,he,measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_univ,show γ {0} = 0 from gaussianReal_absolutelyContinuous _ one_ne_zero
        (measure_singleton _),tsub_zero]
  refine tendsto_order.mpr ⟨?_,fun _ hh => .of_forall fun _ => prob_le_one.trans_lt hh⟩
  intro a ha
  obtain ⟨j,hj⟩ := lt_iSup_iff.mp (ha.trans_eq hu.symm)
  filter_upwards [hr.eventually (gt_mem_nhds (by positivity : 0 < 1/((j:ℝ)+1)))] with n hn
  exact hj.trans_le (measure_mono fun x hx => lt_trans hn hx)

/-- A choice of a label for every sample size and sample. -/
abbrev Selector := ∀ n : ℕ, Data n → Label (stage n)

/-- Eventually in `n`, the selector chooses a label that maximizes the variational score for every
sample. -/
def Maximizes (L : Selector) :=
  ∀ᶠ n in atTop, ∀ d : Data n, ∀ S : Label (stage n), score d S ≤ score d (L n d)

theorem maximizer_exists : ∃ L : Selector, (∀ n, Measurable (L n)) ∧ Maximizes L := by
  have h (n : ℕ) : ∃ f : Data n → Label (stage n), Measurable f ∧
      (1 ≤ n → 1 ≤ stage n → ∀ d, ∀ S : Label (stage n), score d S ≤ score d (f d)) := by
    by_cases hn : 1 ≤ n ∧ 1 ≤ stage n
    · obtain ⟨f,hf,he⟩ := measurable_maximizer hn.1 hn.2 (sample_le n)
      exact ⟨f,hf,fun _ _ => he⟩
    exact ⟨fun _ => special _,measurable_const,fun h₁ h₂ => (hn ⟨h₁,h₂⟩).elim⟩
  choose L hm he using h
  refine ⟨L,hm,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_stage.eventually (eventually_ge_atTop 1)]
    with n hn h'
  exact he n hn h'

theorem Maximizes.tendsto_outside {L : Selector} (h : Maximizes L)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ d, proposal n (L n d) (outside (r n)) ∂nullSampling n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_normal_tail_one hr) tendsto_const_nhds
      ?_
    (.of_forall fun n => (lintegral_mono (fun _ => prob_le_one)).trans (by simp))
  filter_upwards [h,eventually_ge_atTop 1,tendsto_stage.eventually (eventually_ge_atTop 1)]
    with n h₁ hn hm
  have he (d : Data n) := wide_tail_le (L n d)
    (proposalVariance_eq_one d hn hm (sample_le n) _ (h₁ d)) (r n)
  simpa using lintegral_mono (μ := nullSampling n) he

end NonparametricBayes.SpikeSlabGrid

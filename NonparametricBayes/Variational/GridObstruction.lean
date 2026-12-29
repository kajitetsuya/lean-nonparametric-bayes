/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.UnshrunkSignal

/-! # A contradiction to both varying-eigenbasis conclusions
Nieman and Szabó, arXiv:2504.03321v1, Theorems 1 and 2, PDF
pp. 7–8 and (54), pp. 23–24. Theorem 1's exponential
estimate would force the maximizer to contract by the general
event transfer. This conflicts with the unshrunk last direction.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_proposal isProbabilityMeasure_nullSampling
  isProbabilityMeasure_comparator isProbabilityMeasure_hierarchy isProbabilityMeasure_componentPrior

variable {L : Selector}

def selectedGrid (h : ∀ n, Measurable (L n)) (n : ℕ) : Kernel (Data n) Path where
  toFun d := proposal n (L n d)
  measurable' := (measurable_of_countable (proposal (m := stage n) n)).comp (h n)

theorem isMarkovKernel_selectedGrid (h : ∀ n, Measurable (L n)) (n : ℕ) :
    IsMarkovKernel (selectedGrid h n) :=
  ⟨fun _ => isProbabilityMeasure_proposal _ _⟩

attribute [local instance] isMarkovKernel_selectedGrid

theorem isMarkovKernel_gridPosterior (base : Measure Path) [IsProbabilityMeasure base] (n : ℕ) :
    IsMarkovKernel (gridPosterior base n) := by unfold gridPosterior;infer_instance

attribute [local instance] isMarkovKernel_gridPosterior

theorem Maximizes.posterior_comparison (h : Maximizes L) (hm : ∀ n, Measurable (L n)) :
    ∀ᶠ n in atTop, ∀ d : Data n, ∃ z ∈ Ioo (0:ℝ≥0∞) ∞,
      variationalValue (comparator n) (z • gridPosterior (hierarchy n) n d) ≤
      variationalValue (selectedGrid hm n d) (z • gridPosterior (hierarchy n) n d) := by
  filter_upwards [h] with n hn
  intro d
  let z := ∫⁻ f, likelihood d f ∂hierarchy n
  have hz : z ∈ Ioo (0:ℝ≥0∞) ∞ := lintegral_likelihood_mem_Ioo_zero _ _
  refine ⟨z,hz,?_⟩
  have he : z • gridPosterior (hierarchy n) n d = (hierarchy n).withDensity (likelihood d) := by
    change z • weightedUpdate (hierarchy n) (likelihood d) (hierarchy n) = _
    rw [weightedUpdate,ite_eq_left hz,smul_smul,ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne,one_smul]
  rw [he]
  exact hn d (special _)

theorem tendsto_comparator_scaled {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n =>
      (∫⁻ d, klDiv (comparator n) (gridPosterior (hierarchy n) n d) ∂nullSampling n) /
        ENNReal.ofReal (a*information n)) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.mul comparator_condition.2 (Or.inr ENNReal.ofReal_ne_top)
    (tendsto_const_nhds (x := ENNReal.ofReal (1/a))) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_information.eventually (eventually_gt_atTop 0)] with n hn
  have hi : ENNReal.ofReal (1/a) = ENNReal.ofReal (information n) /
      ENNReal.ofReal (a*information n) := by
    rw [← ENNReal.ofReal_div_of_pos (mul_pos ha hn)]
    congr 1
    field_simp
  rw [hi,approximationRatio,ENNReal.div_mul_div_cancel (ENNReal.ofReal_pos.mpr hn).ne'
    ENNReal.ofReal_ne_top]

/-- No exponential bound at the oracle information scale holds
on any sequence of events of probability tending to one. -/
theorem not_eventually_hierarchical_exponential_failure_le {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {G : ∀ n, Set (Data n)} (hg : ∀ᶠ n in atTop, MeasurableSet (G n))
    (he : Tendsto (fun n => nullSampling n (G n)ᶜ) atTop (𝓝 0))
    {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C) :
    ¬ ∀ᶠ n in atTop,
      (∫⁻ d in G n, gridPosterior (hierarchy n) n d (outside (r n)) ∂nullSampling n) ≤
        ENNReal.ofReal (C*exp (-(a*information n))) := by
  intro ht
  obtain ⟨L,hm,h⟩ := maximizer_exists
  have hu : Tendsto (fun n => ∫⁻ d, selectedGrid hm n d (outside (r n)) ∂nullSampling n)
      atTop (𝓝 0) := by
    refine tendsto_variational_selection (P := nullSampling) (V := selectedGrid hm)
      (R := fun n => gridPosterior (hierarchy n) n)
      (S := fun n => gridPosterior (hierarchy n) n)
      (Q := fun n => Kernel.const _ (comparator n)) (u := fun _ => 0)
      (fun _ => measurableSet_outside _) hg (tendsto_information.const_mul_atTop ha)
      (.of_forall fun _ => le_rfl) he (by simp) (tendsto_comparator_scaled ha) hc ht ?_
    filter_upwards [h.posterior_comparison hm] with n hn
    refine ae_of_all _ fun d => ?_
    obtain ⟨z,hz,hs⟩ := hn d
    exact ⟨z,hz,hs,by simp⟩
  exact one_ne_zero (tendsto_nhds_unique (h.tendsto_outside hr) hu)

theorem not_eventually_fixed_grid_failure_le (M : ℝ) {G : ∀ n, Set (Data n)}
    (hg : ∀ᶠ n in atTop, MeasurableSet (G n))
    (he : Tendsto (fun n => nullSampling n (G n)ᶜ) atTop (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) :
    ¬ ∀ᶠ n in atTop,
      (∫⁻ d in G n, gridPosterior (hierarchy n) n d (outside (M*threshold n)) ∂nullSampling n) ≤
        ENNReal.ofReal (C*exp (-(information n/3))) := by
  have hr := tendsto_threshold.const_mul M
  rw [mul_zero] at hr
  simpa only [one_div,mul_comm (3:ℝ)⁻¹,← div_eq_mul_inv] using
    not_eventually_hierarchical_exponential_failure_le hr hg he (by norm_num : (0:ℝ) < 1/3) hc

end NonparametricBayes.SpikeSlabGrid

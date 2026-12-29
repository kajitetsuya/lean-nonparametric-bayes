/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridComparator

/-! # Expected KL to the conditional and the full posterior
Nieman and Szabó, arXiv:2504.03321v1, (19), PDF p. 8 and
Appendix A.4, pp. 23–24. A single deterministic proposal
meets the required small-o approximation property. Even its
expected KL to the hierarchical posterior is negligible.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped NNReal ENNReal Topology
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_nullSampling
    isProbabilityMeasure_coeffLaw
  isProbabilityMeasure_pathComponent isProbabilityMeasure_pathPrior

def comparator (n : ℕ) := proposal n (special (stage n))

def componentPrior (n : ℕ) := pathComponent (special (stage n)) (fun _ => 1)

def hierarchy (n : ℕ) := pathPrior (stage n)

theorem isProbabilityMeasure_comparator (n : ℕ) : IsProbabilityMeasure (comparator n) := by
  unfold comparator proposal
  infer_instance

theorem isProbabilityMeasure_componentPrior (n : ℕ) : IsProbabilityMeasure (componentPrior n) := by
  unfold componentPrior
  infer_instance

theorem isProbabilityMeasure_hierarchy (n : ℕ) : IsProbabilityMeasure (hierarchy n) := by
  unfold hierarchy
  infer_instance

attribute [local instance] isProbabilityMeasure_comparator isProbabilityMeasure_componentPrior
    isProbabilityMeasure_hierarchy

variable {n : ℕ}

theorem le_comparator_hierarchy (d : Data n) (hn : 1 ≤ n) :
    (↑(-price n) : EReal) ≤ variationalValue (comparator n)
      ((hierarchy n).withDensity (likelihood d)) := by
  change _ ≤ gridValue d (special (stage n)) (proposalVariance n (special (stage n)))
  rw [gridValue_eq d _ (proposalVariance_ne _ _),proposalVariance_eq_shrink,EReal.coe_le_coe_iff]
  linarith [dataCost_le_price d hn]

theorem le_comparator_component (d : Data n) (hn : 1 ≤ n) :
    (↑(-price n) : EReal) ≤ variationalValue (comparator n)
      ((componentPrior n).withDensity (likelihood d)) := by
  let S := special (stage n)
  let v := fun _ : Axis (stage n) => shrink n
  have hv : ∀ i, v i ≠ 0 := fun _ => NNReal.coe_ne_zero.mp (shrink_pos n).ne'
  obtain ⟨hk,he⟩ := component_kl S hv
  obtain ⟨hi,hj⟩ := logSample_mean d S v
  have hm : Measurable (logSample d) := (logSample_measurable n).comp measurable_prodMk_left
  have hh := variationalValue_logWeight_eq _ _ hk hm hi (lintegral_likelihood_mem_Ioo_zero _ d).2
  rw [he,hj] at hh
  unfold comparator proposal
  rw [proposalVariance_eq_shrink]
  refine le_trans (b := variationalValue (pathComponent S v)
    ((componentPrior n).withDensity (likelihood d))) ?_ le_rfl
  refine le_trans ?_ hh.symm.le
  apply EReal.coe_le_coe_iff.mpr
  have hp : 0 ≤ log (Fintype.card (Label (stage n))) :=
    log_nonneg (by exact_mod_cast grid_card_pos (stage n))
  unfold S v
  linarith [dataCost_le_price d hn]

def approximationRatio (base : ℕ → Measure Path) [∀ j, IsProbabilityMeasure (base j)] (n : ℕ) :=
  (∫⁻ d, klDiv (comparator n) (gridPosterior (base n) n d) ∂nullSampling n) /
    ENNReal.ofReal (information n)

theorem tendsto_approximationRatio (base : ℕ → Measure Path)
    [∀ j, IsProbabilityMeasure (base j)]
    (h : ∀ n, ∀ d : Data n, 1 ≤ n → (↑(-price n) : EReal) ≤
      variationalValue (comparator n) ((base n).withDensity (likelihood d))) :
    Tendsto (approximationRatio base) atTop (𝓝 0) := by
  have hz := ENNReal.tendsto_ofReal tendsto_one_add_price
  rw [ENNReal.ofReal_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1,tendsto_information.eventually (eventually_gt_atTop 0)]
    with n hn ht
  have he := lintegral_klDiv_weightedUpdate_le (P := nullSampling n) (prior := base n)
    (measurable_likelihood n) (ae_of_all _ fun f => (sample_mean_one_eq_one n f).le)
    (ae_of_all _ (lintegral_likelihood_mem_Ioo_zero _)) (fun _ => comparator n) (price_pos n).le
    (ae_of_all _ fun d => h n d hn)
  rw [ENNReal.ofReal_div_of_pos ht,ENNReal.ofReal_add zero_le_one (price_pos n).le,
    ENNReal.ofReal_one]
  exact ENNReal.div_le_div_right he _

theorem comparator_condition :
    Tendsto (approximationRatio componentPrior) atTop (𝓝 0) ∧
    Tendsto (approximationRatio hierarchy) atTop (𝓝 0) :=
  ⟨tendsto_approximationRatio _ (fun _ => le_comparator_component),
    tendsto_approximationRatio _ (fun _ => le_comparator_hierarchy)⟩

end NonparametricBayes.SpikeSlabGrid

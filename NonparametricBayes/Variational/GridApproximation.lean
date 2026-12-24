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

attribute [local instance] design_probability truth_probability coeffLaw_probability
  pathComponent_probability pathPrior_probability

def comparator (n : ℕ) := proposal n (special (stage n))

def componentPrior (n : ℕ) := pathComponent (special (stage n)) (fun _ => 1)

def hierarchy (n : ℕ) := pathPrior (stage n)

theorem comparator_probability (n : ℕ) : IsProbabilityMeasure (comparator n) := by
  unfold comparator proposal
  infer_instance

theorem componentPrior_probability (n : ℕ) : IsProbabilityMeasure (componentPrior n) := by
  unfold componentPrior
  infer_instance

theorem hierarchy_probability (n : ℕ) : IsProbabilityMeasure (hierarchy n) := by
  unfold hierarchy
  infer_instance

attribute [local instance] comparator_probability componentPrior_probability hierarchy_probability

variable {n : ℕ}

theorem comparator_hierarchy_value (d : Data n) (hn : 1 ≤ n) :
    (↑(-price n) : EReal) ≤ variationalValue (comparator n)
      ((hierarchy n).withDensity (likelihood d)) := by
  change _ ≤ gridValue d (special (stage n)) (proposalVariance n (special (stage n)))
  rw [gridValue_eq d _ (proposalVariance_ne _ _),proposalVariance_special,EReal.coe_le_coe_iff]
  linarith [price_bound d hn]

theorem comparator_component_value (d : Data n) (hn : 1 ≤ n) :
    (↑(-price n) : EReal) ≤ variationalValue (comparator n)
      ((componentPrior n).withDensity (likelihood d)) := by
  let S := special (stage n)
  let v := fun _ : Axis (stage n) => shrink n
  have hv : ∀ i, v i ≠ 0 := fun _ => NNReal.coe_ne_zero.mp (shrink_pos n).ne'
  obtain ⟨hk,he⟩ := component_kl S hv
  obtain ⟨hi,hj⟩ := logSample_mean d S v
  have hm : Measurable (logSample d) := (logSample_measurable n).comp measurable_prodMk_left
  have hh := variationalValue_logWeight _ _ hk hm hi (sample_normalizer _ d).2
  rw [he,hj] at hh
  unfold comparator proposal
  rw [proposalVariance_special]
  refine le_trans (b := variationalValue (pathComponent S v)
    ((componentPrior n).withDensity (likelihood d))) ?_ le_rfl
  refine le_trans ?_ hh.symm.le
  apply EReal.coe_le_coe_iff.mpr
  have hp : 0 ≤ log (Fintype.card (Label (stage n))) :=
    log_nonneg (by exact_mod_cast grid_card_pos (stage n))
  unfold S v
  linarith [price_bound d hn]

def approximationRatio (base : ℕ → Measure Path) [∀ j, IsProbabilityMeasure (base j)] (n : ℕ) :=
  (∫⁻ d, klDiv (comparator n) (gridPosterior (base n) n d) ∂truth n) /
    ENNReal.ofReal (information n)

theorem approximationRatio_zero (base : ℕ → Measure Path)
    [∀ j, IsProbabilityMeasure (base j)]
    (h : ∀ n, ∀ d : Data n, 1 ≤ n → (↑(-price n) : EReal) ≤
      variationalValue (comparator n) ((base n).withDensity (likelihood d))) :
    Tendsto (approximationRatio base) atTop (𝓝 0) := by
  have hz := ENNReal.tendsto_ofReal price_negligible
  rw [ENNReal.ofReal_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1,information_diverges.eventually (eventually_gt_atTop 0)]
    with n hn ht
  have he := integrated_update_price (P := truth n) (prior := base n)
    (measurable_likelihood n) (ae_of_all _ fun f => (sample_mean_one n f).le)
    (ae_of_all _ (sample_normalizer _)) (fun _ => comparator n) (price_pos n).le
    (ae_of_all _ fun d => h n d hn)
  rw [ENNReal.ofReal_div_of_pos ht,ENNReal.ofReal_add zero_le_one (price_pos n).le,
    ENNReal.ofReal_one]
  exact ENNReal.div_le_div_right he _

theorem comparator_condition :
    Tendsto (approximationRatio componentPrior) atTop (𝓝 0) ∧
    Tendsto (approximationRatio hierarchy) atTop (𝓝 0) :=
  ⟨approximationRatio_zero _ (fun _ => comparator_component_value),
    approximationRatio_zero _ (fun _ => comparator_hierarchy_value)⟩

end NonparametricBayes.SpikeSlabGrid

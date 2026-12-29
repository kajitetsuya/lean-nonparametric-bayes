/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridSpectrum

/-! # Oracle hypotheses and the growing-grid counterexample
Nieman and Szabó, arXiv:2504.03321v1, Theorems 1–2, PDF
pp. 6–8. Use the oracle multiplier log n. The active tail
vanishes for every label. Each grid is finite, with equal
component radii and a uniform hyperprior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_proposal cells_nonempty
    isProbabilityMeasure_pathComponent
  isProbabilityMeasure_comparator isProbabilityMeasure_hierarchy isProbabilityMeasure_componentPrior
  isMarkovKernel_gridPosterior isProbabilityMeasure_nullSampling

theorem label_log_price_eq {m : ℕ} (S : Label m) :
    -log ((uniformOn univ).real {S}) = log (Fintype.card (Label m)) := by
  rw [measureReal_def,measure_uniformOn_eq_inv_card,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    log_inv,neg_neg]

theorem eventually_active_cutoff_eq_zero :
    ∀ᶠ n : ℕ in atTop, ∀ S : Label (stage n), ∀ z : Coeff (stage n), ∀ x : Point,
      ∑ i, (if (n/(log n)^2)^((1:ℝ)/9) < (index i:ℝ) then z i * basis S i x else 0) = 0 := by
  filter_upwards [eventually_rank_below_cutoff_le] with n hn
  exact fun S z x => cutoff_tail_eq_zero n S z x hn

def priorMass {m : ℕ} (S : Label m) (r : ℝ) :=
  (pathComponent S (fun _ => 1)).real {f | √(energy f) ≤ r}

theorem exists_neg_log_priorMass_le_neg {ξ : ℝ} (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, ∀ m, ∀ S : Label m, ∀ r : ℝ, 0 < r → r ≤ 1 →
      -log (priorMass S (ξ*r)) ≤ c*(-log (priorMass S r)) := by
  refine ⟨1+(-log ξ)/normalUnitCost,fun m S r hr hu => ?_⟩
  rw [priorMass,priorMass,measureReal_pathComponent_eq_euclideanMass,
      measureReal_pathComponent_eq_euclideanMass]
  exact neg_log_euclideanMass_le _ hξ hr hu

theorem exists_grid_oracle {K : ℝ} (hk : 1 ≤ K) :
    ∃ ε : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < ε n ∧ ∀ S : Label (stage n),
        priorMass S (K*ε n) = exp (-(n*(ε n)^2))) ∧
      Tendsto (fun n : ℕ => n*(ε n)^2) atTop atTop ∧
      Tendsto (fun n : ℕ => ε n/threshold n) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, max (threshold n) (log n*ε n) = threshold n) ∧
      Tendsto (fun n : ℕ => log (Fintype.card (Label (stage n))) / information n)
        atTop (𝓝 0) ∧
      Tendsto (approximationRatio componentPrior) atTop (𝓝 0) := by
  obtain ⟨ε,hε⟩ := exists_common_radius hk
  have h := (eventually_ge_atTop 1).mono hε
  obtain ⟨ha,hb,_,hd⟩ := common_radius_limits hk h
  refine ⟨ε,?_,ha,hb,hd,tendsto_log_card_label,comparator_condition.1⟩
  filter_upwards [h] with n hn
  exact ⟨hn.1,fun S => (measureReal_pathComponent_eq_euclideanMass S _).trans hn.2⟩

theorem selectedGrid_contraction_counterexample {L : Selector} (h : Maximizes L) (M : ℝ) :
    Tendsto (fun n => ∫⁻ d, proposal n (L n d)
      {f | M*threshold n ≤ √(energy f)} ∂nullSampling n) atTop (𝓝 1) := by
  have hz := tendsto_threshold.const_mul M
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h.tendsto_outside hz)
    tendsto_const_nhds ?_ ?_
  · intro n
    refine lintegral_mono fun d => measure_mono ?_
    intro f hx
    exact (show M*threshold n < √(energy f) from hx).le
  exact fun _ => (lintegral_mono (fun _ => prob_le_one)).trans (by simp)

theorem grid_kl_measurable (n : ℕ) :
    Measurable (fun d => klDiv (comparator n) (gridPosterior (componentPrior n) n d)) :=
  kernel_klDiv_measurable (Kernel.const _ (comparator n)) (gridPosterior (componentPrior n) n)

end NonparametricBayes.SpikeSlabGrid

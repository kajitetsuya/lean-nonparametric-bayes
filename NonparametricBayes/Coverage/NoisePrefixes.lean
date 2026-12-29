/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.VisitError
public import NonparametricBayes.Coverage.ScoreBlocks

/-! # One Gaussian event for all block and prefix sizes
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26. Use the strong law once for the raw noises. The event does not depend on the truth, design spectrum, or selected smoothness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise Finset
open scoped Topology

def sums (z : Seq) (m : ℕ) := ∑ i ∈ range m, z i^2

def balanced (K : ℕ) := {z : Seq | ∀ m ≥ K,
    3*(m:ℝ)/4 ≤ sums z m ∧ sums z m ≤ 5*(m:ℝ)/4}

theorem measurableSet_balanced (K : ℕ) : MeasurableSet (balanced K) := by
  simp only [balanced,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable (fun z => sums z m) := by unfold sums;fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem balanced_mono : Monotone balanced := fun _ _ h _ hx m hm => hx m (h.trans hm)

theorem ae_exists_mem_balanced : ∀ᵐ z ∂standard ℕ, ∃ K, z ∈ balanced K := by
  have ht := ae_tendsto_sample_average (f := fun x : ℝ => x^2) (by fun_prop)
    (normal_pow_integrable 0 1 2)
  have he : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by simpa using normal_second_eq 1
  rw [he] at ht
  filter_upwards [ht] with z hz
  have hh := hz.eventually (Icc_mem_nhds (by norm_num : (3/4:ℝ) < 1)
    (by norm_num : (1:ℝ) < 5/4))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hh.and (eventually_gt_atTop 0))
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,hp⟩ := hK m hm
  have hu : 0 < (m:ℝ) := by positivity
  unfold sums
  constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_le_iff₀ hu).mp h₂]

theorem tendsto_measure_standard_compl_balanced :
    Tendsto (fun K => standard ℕ (balanced K)ᶜ) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (μ := standard ℕ)
    (s := fun K => (balanced K)ᶜ) (fun K => (measurableSet_balanced K).compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.mpr (balanced_mono h)) ⟨0,measure_ne_top _ _⟩
  have hz : standard ℕ (⋂ K, (balanced K)ᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_exists_mem_balanced] with z h
    obtain ⟨K,hK⟩ := h
    exact fun hh => mem_iInter.mp hh K hK
  rw [hz] at ht
  exact ht

theorem le_balanced_block {K m : ℕ} {z : Seq} (hz : z ∈ balanced K) (hm : K ≤ m) :
    (m:ℝ)/4 ≤ ∑ i ∈ Finset.Ico m (2*m), z i^2 := by
  have hh := (hz (2*m) (by omega)).1
  unfold sums at hh
  rw [← sum_range_add_sum_Ico _ (show m ≤ 2*m by omega),Nat.cast_mul,Nat.cast_ofNat] at hh
  have hu := (hz m hm).2
  unfold sums at hu
  linarith

end NonparametricBayes.AdaptiveCredibleBall

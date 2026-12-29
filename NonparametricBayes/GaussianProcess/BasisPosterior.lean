/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.BasisExperiment

/-! # Posterior concentration on unseen indices in a finite prefix
Rosa, arXiv:2512.20503v1, Theorem 3. The empirical loss is zero for almost every
posterior draw. With probability tending to one the posterior
mass lies inside the growing approximation space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram
open scoped Topology
attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample
    isProbabilityMeasure_prior isMarkovKernel_response

variable {n : ℕ} {R : Kernel (Data n) ℕ} [IsMarkovKernel R]

theorem ae_measure_zeroSample_singleton_eq_zero (hR : IsPosterior prior (response n) R) :
    ∀ᵐ x ∂sample design n, ∀ j, data j x ≠ zeroSample x → R (zeroSample x) {j} = 0 := by
  refine ae_all_iff.mpr fun j => ?_
  let D := {z : Data n | data j z.1 ≠ z}
  have hd : MeasurableSet D :=
    (measurableSet_eq_fun ((data_measurable j).comp measurable_fst) measurable_id).compl
  have hz : response n j D = 0 := by
    rw [response_apply,Measure.map_apply (data_measurable j) hd]
    exact measure_mono_null (t := ∅) (fun _ hx => hx rfl) measure_empty
  exact ae_of_ae_map zeroSample_measurable.aemeasurable
      (absolutelyContinuous_map_zeroSample.ae_le (ae_measure_singleton_eq_zero hR j hd hz))

theorem lintegral_sample_eq_zero (hR : IsPosterior prior (response n) R) (e : ℝ) :
    (∫⁻ x, R (zeroSample x) {j | n*e^2 < empiricalLoss x (basis j)} ∂sample design n) = 0 := by
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero_fun
  filter_upwards [ae_measure_zeroSample_singleton_eq_zero hR] with x hx
  apply countable_null_eq_zero
  intro j hj
  apply hx
  intro he
  have hg : basis j ∘ x = 0 := congrArg Prod.snd he
  have hu : empiricalLoss x (basis j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hh : basis j (x i) = 0 := congrFun hg i
    simp [hh]
  change n*e^2 < empiricalLoss x (basis j) at hj
  exact hj.not_ge (hu.trans_le (by positivity))

theorem lintegral_sample_le (hR : IsPosterior prior (response n) R) :
    (∫⁻ x, R (zeroSample x) (Ici (100*level n)) ∂sample design n) ≤
      sample design n (blocked n) + (level n:ℝ≥0∞) * ENNReal.ofReal ((1/2:ℝ)^level n) := by
  refine le_trans (reproduced_le hR data_measurable (response_apply n) measurableSet_Ici
    (slot (t := level n)) (fun _ => measure_prior_singleton_ne_zero _) prefix_price_le
      (S := blocked n) ?_)
    (by rw [Fintype.card_fin])
  intro x hx
  have hh : x ∈ ⋃ i : Fin (level n), avoid n (cell (slot i)) := not_not.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hh
  exact ⟨i,matching_eq hi⟩

theorem tendsto_tail_zero {Q : ∀ n, Kernel (Data n) ℕ} [∀ n, IsMarkovKernel (Q n)]
    (hQ : ∀ n, IsPosterior prior (response n) (Q n)) :
    Tendsto (fun n => ∫⁻ x, Q n (zeroSample x) (Ici (100*level n)) ∂sample design n)
      atTop (𝓝 0) := by
  have ht := tendsto_measure_sample_blocked.add tendsto_price_vanish
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => lintegral_sample_le (hQ n))

end NonparametricBayes.UnseenBasis

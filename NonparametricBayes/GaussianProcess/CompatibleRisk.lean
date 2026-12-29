/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CompatibleLabels

/-! # Posterior risk from a finite family of exact reproductions
Rosa, arXiv:2512.20503v1, Theorem 3. Labels with small prior mass can still reproduce
most truth samples if the matching label depends on the sample.
The needed pointwise property is local to each observed sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

variable {Θ X Ω I : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace X] [MeasurableSpace Ω] [Fintype I]
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    {P : Measure Ω} {y : Ω → X} {g : Θ → Ω → X}

theorem reproduced_le (hR : IsPosterior prior K R)
    (hg : ∀ j, Measurable (g j)) (hk : ∀ j, K j = P.map (g j))
    {A : Set Θ} (ha : MeasurableSet A) (l : I → Θ) {b : ℝ≥0∞}
    (hp : ∀ i, prior {l i} ≠ 0) (hb : ∀ i, prior A ≤ b * prior {l i})
    {S : Set Ω} (hs : ∀ z ∉ S, ∃ i, g (l i) z = y z) :
    (∫⁻ z, R (y z) A ∂P) ≤ P S + Fintype.card I*b := by
  let f := fun (i : I) z => R (g (l i) z) A
  have hf (i) : Measurable (f i) := (R.measurable_coe ha).comp (hg _)
  have h (i) : (∫⁻ z, f i z ∂P) ≤ b := by
    have he := (atom_average_le hR ha (l i)).trans (hb i)
    rw [hk,lintegral_map (R.measurable_coe ha) (hg _),mul_comm (prior {l i})] at he
    exact (ENNReal.mul_le_mul_iff_left (hp i) (measure_ne_top _ _)).mp he
  let T := toMeasurable P S
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have he (z) : R (y z) A ≤ T.indicator (1 : Ω → ℝ≥0∞) z + ∑ i, f i z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem (subset_toMeasurable P S hz),Pi.one_apply]
      exact prob_le_one.trans le_self_add
    obtain ⟨i,hi⟩ := hs z hz
    rw [← hi]
    exact le_trans (Finset.single_le_sum (f := fun j => f j z)
      (fun _ _ => bot_le) (Finset.mem_univ i)) le_add_self
  refine (lintegral_mono he).trans ?_
  rw [lintegral_add_left (show Measurable (T.indicator (1 : Ω → ℝ≥0∞)) from measurable_const.indicator ht),lintegral_indicator_one ht,
    measure_toMeasurable,lintegral_finsetSum _ (fun i _ => hf i)]
  exact add_le_add le_rfl (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

omit [MeasurableSingletonClass Θ] in
theorem countable_null_eq_zero [Countable Θ] (μ : Measure Θ) (A : Set Θ)
    (h : ∀ i ∈ A, μ {i} = 0) : μ A = 0 := by
  refine measure_mono_null ?_ (show μ (⋃ i ∈ A, ({i} : Set Θ)) = 0 from
    (measure_biUnion_null_iff (Set.to_countable A)).mpr h)
  intro i hi
  exact mem_iUnion₂.mpr ⟨i,hi,rfl⟩

end NonparametricBayes.UnseenBasis

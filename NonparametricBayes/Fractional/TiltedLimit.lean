/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TiltedRemainder
public import NonparametricBayes.Fractional.TiltedRow

/-! # Posterior concentration from tilted testing cells
GV (2017), Theorem 8.36, p. 220. Each index can have a different
sample size. The sieve and the residual are controlled separately.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {I : Type*} {L : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {n : I → ℕ} {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {q : ∀ i, Θ i → X i → ℝ} {W S : ∀ i, Set (Θ i)} {d : ∀ i, Θ i → ℝ}
    {u r : I → ℝ} {δ : I → ℝ≥0∞} {J : ℕ}
    (F : ∀ i, Kernel (Fin (n i) → X i) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    (hm : ∀ i, Measurable (Function.uncurry (q i)))
    (hs : ∀ i, MeasurableSet (S i)) (hd : ∀ i, Measurable (d i))
    (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, TiltedRow (P i) (π i) (q i) (n i) (W i) (S i) (d i) (u i) (r i) (δ i) J)

include h hs hδ in
theorem rejects_tilted_residual :
    Rejects L (fun i => sampleLaw (P i) (n i))
      (fun i => updateKernel (π i) (repeatedWeight (q i) (n i)) (repeatedWeight_measurable (hm i) _) (F i))
      (fun i => (S i)ᶜ) := by
  refine tilted_rejects_off_sieve (fun i => repeatedWeight_measurable (hm i) (n i)) F
    (fun i => (hs i).compl) hδ (W := W) (v := fun i => n i * u i) ?_
  filter_upwards [h] with i hi
  obtain ⟨_,hu,_,_,hW,hp,hf,_,hn,hc,_,_,ho⟩ := hi
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hu,hW,hp,hf,?_,?_⟩
  · intro θ hθ
    obtain ⟨f,hf',hh,hv,hr⟩ := hc θ hθ
    exact logWeightBudget_sampleLaw hf' hh hv hr _
  simp_rw [repeatedWeight_mean_eq (hm i) hn]
  exact ho

include h hs hδ hd in
theorem rejects_tilted_scale (m : I → ℕ)
    (hj : ∀ᶠ i in L, J ≤ m i ∧ 0 < m i)
    (hv : ∀ᶠ i in L, n i*(r i)^2 ≤ layerScale (1/24) (n i*(r i)^2) (m i))
    (ht : Tendsto (fun i => layerScale (1/24) (n i*(r i)^2) (m i)) L atTop) :
    Rejects L (fun i => sampleLaw (P i) (n i))
      (fun i => updateKernel (π i) (repeatedWeight (q i) (n i)) (repeatedWeight_measurable (hm i) _) (F i))
      (fun i => {θ | 2*((m i:ℝ)*r i) < d i θ}) := by
  let A := fun i => {θ ∈ S i | 2*((m i:ℝ)*r i) < d i θ}
  have ha (i) : MeasurableSet (A i) := (hs i).inter (measurableSet_lt measurable_const (hd i))
  have hu : Rejects L (fun i => sampleLaw (P i) (n i))
      (fun i => updateKernel (π i) (repeatedWeight (q i) (n i)) (repeatedWeight_measurable (hm i) _) (F i)) A := by
    apply rejects_of_mean ha
    have hh := layerSeries_tendsto ht
    have he : Tendsto (fun i => ENNReal.ofReal (1 / layerScale (1/24)
        (n i*(r i)^2) (m i))) L (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
    have hlim := (hh.add he).add hh
    simp only [zero_add] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [h,hj,hv,ht.eventually (eventually_gt_atTop 0)] with i hi hj' hv' ht'
    obtain ⟨hr,_,hle,_,hW,hp,hf,hi',hn,hc,hcov,hp',_⟩ := hi
    exact lintegral_sampleLaw_le_layerSeries (hm i) hi' hn (F i) hf hW hp (hs i) hr hle (hd i)
      hc hcov hp' hj'.1 hj'.2 ht' hv'
  apply (hu.union (rejects_tilted_residual F hm hs hδ h)).mono
  exact Eventually.of_forall fun i θ hθ => by
    by_cases he : θ ∈ S i
    · exact Or.inl ⟨he,hθ⟩
    exact Or.inr he

end NonparametricBayes

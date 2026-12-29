/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.FaceSupport
public import NonparametricBayes.Posterior.ContinuityBasis
public import NonparametricBayes.Posterior.PartitionLaw
public import NonparametricBayes.Dirichlet.ProcessReinforce

/-! # Dirichlet process neighborhoods of finite continuity vectors
GV (2017), proof of Theorem 4.15, pp. 73–74. The support condition on
open sets suffices even if the target is singular relative to base.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

theorem IsDirichletProcess.partition_positive (h : IsDirichletProcess α D)
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {f : X → I} (hf : Measurable f) (P : ProbabilityMeasure X)
    (hs : ∀ i, α (f ⁻¹' {i}) = 0 → (P : Measure X) (f ⁻¹' {i}) = 0)
    {V : Set (I → ℝ)} (hv : V ∈ 𝓝 (partitionVector f P)) :
    0 < D (partitionVector f ⁻¹' V) := by
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hv
  apply lt_of_lt_of_le _ (measure_mono (preimage_mono hw))
  rw [← Measure.map_apply (measurable_partitionVector hf) ho.measurableSet, h.2 I f hf]
  refine dirichletLaw_positive_nhds (fun _ => measureReal_nonneg) (partitionVector_sum hf P)
    ?_ (ho.mem_nhds hx)
  intro i hi
  have hz : α (f ⁻¹' {i}) = 0 := by
    by_contra hne
    exact (ENNReal.toNNReal_pos hne (measure_ne_top _ _)).ne' hi
  simp [Measure.real, hs i hz]

variable [TopologicalSpace X]

theorem IsDirichletProcess.continuity_positive (h : IsDirichletProcess α D)
    (P : ProbabilityMeasure X)
    (hP : ∀ U : Set X, IsOpen U → α U = 0 → (P : Measure X) U = 0)
    {n : ℕ} (S : Fin n → Set X) (hs : ∀ i, MeasurableSet (S i))
    (hb : ∀ i, (P : Measure X) (frontier (S i)) = 0)
    (V : Fin n → Set ℝ≥0) (hv : ∀ i, V i ∈ 𝓝 (P (S i))) :
    0 < D {Q : ProbabilityMeasure X | ∀ i, Q (S i) ∈ V i} := by
  classical
  let f := fun x i => if x ∈ S i then true else false
  have hf : Measurable f := Measurable.of_eval fun i =>
    Measurable.ite (hs i) measurable_const measurable_const
  have hz (j : Fin n → Bool) (hj : α (f ⁻¹' {j}) = 0) :
      (P : Measure X) (f ⁻¹' {j}) = 0 := by
    let A := fun i => if j i then S i else (S i)ᶜ
    have he : f ⁻¹' {j} = ⋂ i ∈ Finset.univ, A i := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter, Finset.mem_univ,
        forall_true_left]
      exact forall_congr' fun i => by cases hi : j i <;> simp [A, f, hi]
    have hA (i) : (P : Measure X) (frontier (A i)) = 0 := by
      cases hi : j i <;> simp [A,hi,frontier_compl,hb i]
    have hh : (P : Measure X) (frontier (f ⁻¹' {j})) = 0 := by
      rw [he]
      exact measure_frontier_iInter_eq_zero _ _ hA _
    have hi := hP _ isOpen_interior (measure_mono_null interior_subset hj)
    apply measure_mono_null _ (measure_union_null hi hh)
    exact fun x hx => or_iff_not_imp_left.mpr fun hn => ⟨subset_closure hx, hn⟩
  let T := fun i => Finset.univ.filter (fun j : Fin n → Bool => j i = true)
  let g := fun i (y : (Fin n → Bool) → ℝ) => ∑ j ∈ T i, (y j).toNNReal
  have hg (i) : Continuous (g i) :=
    continuous_finsetSum _ fun j _ => continuous_real_toNNReal.comp (continuous_apply j)
  have he (i) (Q : ProbabilityMeasure X) : g i (partitionVector f Q) = Q (S i) := by
    have ht : f ⁻¹' (T i : Set (Fin n → Bool)) = S i := by ext x; simp [T,f]
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ht,
        ← sum_ofReal_partitionVector_eq hf]
    unfold g
    rw [ENNReal.ofNNReal_finsetSum]
    rfl
  let W := ⋂ i, g i ⁻¹' V i
  have hw : W ∈ 𝓝 (partitionVector f P) := by
    apply Filter.iInter_mem.mpr
    intro i
    exact (hg i).continuousAt.preimage_mem_nhds (by rw [he]; exact hv i)
  refine (h.partition_positive hf P hz hw).trans_le (measure_mono ?_)
  intro Q hQ i
  rw [← he]
  exact mem_iInter.mp hQ i

end NonparametricBayes

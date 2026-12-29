/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Function

/-! # A common order for a finite family of mixtures
GV (2017), Theorem 8.36, p. 220. Apply Sion with the mixing
simplex as the compact side. The power interval is open, so
neither continuity nor common support at the endpoints is needed.
-/
@[expose] public section
open Set
namespace NonparametricBayes

/-- Finite-dimensional weight vectors in the ordinary coordinate space
used by Mathlib's topological minimax theorem. -/
def mixWeights (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem mixWeights_convex (J : Type*) [Fintype J] : Convex ℝ (mixWeights J) := by
  intro w hw v hv a b ha hb he
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hw.1 i)) (mul_nonneg hb (hv.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hw.2,hv.2,mul_one,he]

theorem mixWeights_compact (J : Type*) [Fintype J] : IsCompact (mixWeights J) := by
  have hc : IsClosed (mixWeights J) := by
    have he : mixWeights J = (⋂ i : J, {f : J → ℝ | 0 ≤ f i}) ∩ {f | ∑ i, f i = 1} := by
      ext; simp [mixWeights]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine isCompact_Icc.of_isClosed_subset hc (show mixWeights J ⊆ Icc 0 1 from ?_)
  exact fun _ h => ⟨h.1,fun i =>
    (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2⟩

theorem exists_common_power {J : Type*} [Fintype J] {f : (J → ℝ) → ℝ → ℝ}
    (hn : (mixWeights J).Nonempty)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn (fun w => f w t) (mixWeights J))
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (mixWeights J) (fun w => f w t))
    (ht : ∀ w ∈ mixWeights J, ContinuousOn (f w) (Ioo 0 1))
    (hv : ∀ w ∈ mixWeights J, ConvexOn ℝ (Ioo 0 1) (f w))
    {b : ℝ} (h : ∀ w ∈ mixWeights J, ∃ t ∈ Ioo (0:ℝ) 1, f w t < b) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ w ∈ mixWeights J, f w t < b := by
  let T := Ioo (0:ℝ) 1
  let S := mixWeights J
  let g := fun w t => -f w t
  have h1 : ∀ t ∈ T, LowerSemicontinuousOn (fun w => g w t) S :=
    fun t h => (hw t h).neg.lowerSemicontinuousOn
  have h2 : ∀ t ∈ T, QuasiconvexOn ℝ S (fun w => g w t) :=
    fun t h => (hc t h).neg.quasiconvexOn
  have h3 : ∀ w ∈ S, UpperSemicontinuousOn (g w) T :=
    fun w h => (ht w h).neg.upperSemicontinuousOn
  have h4 : ∀ w ∈ S, QuasiconcaveOn ℝ T (g w) :=
    fun w h => (hv w h).neg.quasiconcaveOn
  have hs : IsCompact S := mixWeights_compact J
  have he : ∃ s : Finset T, ∀ w ∈ S, ∃ i ∈ s, -b < g w i := by
    rw [← LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset hs h1,
      Set.disjoint_iff_inter_eq_empty]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro w ⟨hW,hu⟩
    obtain ⟨t,hT,hl⟩ := h w hW
    simp only [mem_iInter,mem_preimage,mem_Iic] at hu
    exact (neg_lt_neg hl).not_ge (hu t hT)
  obtain ⟨s,hs'⟩ := he
  have h5 (w) (hW : w ∈ S) : ∃ t ∈ Subtype.val '' (s : Set T), -b < g w t := by
    obtain ⟨i,hi,hl⟩ := hs' w hW
    exact ⟨i,⟨i,hi,rfl⟩,hl⟩
  obtain ⟨t,ht',hu⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite hn hs h1 h2
    (convex_Ioo _ _) h3 h4 (mixWeights_convex J) (Set.toFinite _)
    (Subtype.coe_image_subset T ↑s) h5
  exact ⟨t,ht',fun w hW => neg_lt_neg_iff.mp (hu w hW)⟩

end NonparametricBayes

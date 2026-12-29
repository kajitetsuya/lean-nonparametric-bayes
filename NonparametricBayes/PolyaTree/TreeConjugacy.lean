/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeWindow

/-! # Exact labeled-sample conjugacy for binary trees
GV (2017), Theorem 3.21, pp. 49–50. The posterior kernel has the
updated independent Dirichlet law at every observed vector.
There is no need to condition on a positive infinite data atom.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem tree_rect_ext {n : ℕ} {U : Type*} [MeasurableSpace U]
    {P Q : Measure (TreeData n × U)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {B : Set U} (m : ℕ)
    (h : ∀ k ≥ m, ∀ x : TreeData n, P (windowCell x k ×ˢ B) = Q (windowCell x k ×ˢ B))
    {s : Set (TreeData n)} (hs : MeasurableSet s) :
    P (s ×ˢ B) = Q (s ×ˢ B) := by
  let L := fun R : Measure (TreeData n × U) => (R.restrict (Prod.snd ⁻¹' B)).fst
  have he (R : Measure (TreeData n × U)) (t : Set (TreeData n)) (ht : MeasurableSet t) :
      L R t = R (t ×ˢ B) := by
    unfold L
    rw [Measure.fst_apply ht,Measure.restrict_apply (measurable_fst ht)]
    rfl
  have : IsFiniteMeasure (L P) := by unfold L;infer_instance
  have hh : L P = L Q := by
    refine window_measure_ext m fun k hk x => ?_
    rw [he _ _ (measurableSet_windowCell _ _),he _ _ (measurableSet_windowCell _ _)]
    exact h k hk x
  rw [← he _ _ hs,← he _ _ hs,hh]

theorem updatedTree_isPosterior {a : List Bool → Bool → ℝ≥0} (ha : ∀ l i, 0 < a l i) (n : ℕ) :
    IsPosterior (treePrior a) (binaryTreeExperiment n) (updatedTree a n) := by
  classical
  unfold IsPosterior
  refine ext_of_generate_finite
    (image2 (· ×ˢ ·) {s : Set (TreeData n) | MeasurableSet s}
      (coordinateBoxes (fun _ : List Bool => Bool → ℝ)))
    (generateFrom_eq_prod generateFrom_measurableSet generateFrom_coordinateBoxes_eq_pi
      isCountablySpanning_measurableSet isCountablySpanning_coordinateBoxes).symm
    (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_coordinateBoxes) ?_
    (by simp [Measure.map_apply measurable_swap])
  rintro _ ⟨s,hs,_,⟨I,U,hU,hu,rfl⟩,rfl⟩
  have hb : MeasurableSet (univ.pi U) := by
    rw [box_restrict_eq hu]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hU i
  refine tree_rect_ext (I.sup List.length + 1) ?_ hs
  intro k hk x
  have he : univ.pi U = Set.pi (shallowNodes Bool k : Set (List Bool)) U := by
    refine box_restrict_eq fun l hl => hu l ?_
    intro hi
    have hh : l.length < k :=
      lt_of_le_of_lt (Finset.le_sup (f := List.length) hi) (Nat.lt_of_succ_le hk)
    exact hl (by simpa [shallowNodes] using hh)
  have hm := measurableSet_windowCell x k
  rw [Measure.compProd_apply_prod hm hb,Measure.map_apply measurable_swap (hm.prod hb),
    preimage_swap_prod,Measure.compProd_apply_prod hb hm,he,lintegral_restrict_treePrior_eq ha x hU
      k,
    ← setLIntegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with y hy using updatedTree_window_eq a hy hU

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeConjugacy

/-! # Trees with arbitrary independent split laws
The split vectors at the nodes are independent, with any laws on the interior of the simplex. Atoms are allowed, so the class contains spike-and-slab splits. The posterior of a labeled sample has independent split vectors, and each law is updated with the labels at its own node. The case of Dirichlet laws is `updatedTree_isPosterior`.
-/
@[expose] public section
noncomputable section
open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

/-- Interior split laws at every node. -/
def InteriorSplits (ρ : List Bool → Measure (Bool → ℝ)) : Prop :=
  ∀ l, ∀ᵐ p ∂ρ l, (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- Independent split vectors at the nodes. -/
def nodePrior (ρ : List Bool → Measure (Bool → ℝ)) [∀ l, IsProbabilityMeasure (ρ l)] : Measure SplitArray := Measure.infinitePi ρ

/-- The update of one split law with a list of labels. -/
def splitUpdate (ρ : Measure (Bool → ℝ)) (y : List Bool) : Measure (Bool → ℝ) := weightedUpdate ρ (categoricalWeight y) ρ

theorem categorical_pos {p : Bool → ℝ} (hp : ∀ i, 0 < p i) (y : List Bool) : 0 < categoricalWeight y p := by
  induction y with
  | nil => simp [categoricalWeight]
  | cons b y ih =>
    have h : categoricalWeight (b::y) p = ENNReal.ofReal (p b)*categoricalWeight y p := by simp [categoricalWeight]
    rw [h]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hp b)).ne' ih.ne'

theorem categorical_le {p : Bool → ℝ} (hp : ∀ i, 0 < p i) (h : ∑ i, p i = 1) (y : List Bool) :
    categoricalWeight y p ≤ 1 := by
  have hb (b : Bool) : ENNReal.ofReal (p b) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [Fintype.sum_bool] at h
    cases b
    · linarith [hp true]
    · linarith [hp false]
  induction y with
  | nil => simp [categoricalWeight]
  | cons b y ih =>
    have h₁ : categoricalWeight (b::y) p = ENNReal.ofReal (p b)*categoricalWeight y p := by simp [categoricalWeight]
    rw [h₁]
    exact mul_le_one (hb b) ih

theorem lintegral_categoricalWeight_mem_Ioo_zero {ρ : Measure (Bool → ℝ)} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ p ∂ρ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (y : List Bool) : ∫⁻ p, categoricalWeight y p ∂ρ ∈ Ioo 0 ∞ := by
  constructor
  · refine (lintegral_pos_iff_support (measurable_categoricalWeight y)).mpr ?_
    have h₁ : ρ (Function.support (categoricalWeight y)) = 1 := by
      refine (prob_compl_eq_zero_iff (measurable_categoricalWeight y (measurableSet_singleton 0).compl)).mp ?_
      exact ae_iff.mp (h.mono fun p hp => (categorical_pos hp.1 y).ne')
    rw [h₁]
    exact one_pos
  · refine (lintegral_mono_ae (h.mono fun p hp => categorical_le hp.1 hp.2 y)).trans_lt ?_
    simp

theorem splitUpdate_integral_eq {ρ : Measure (Bool → ℝ)} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ p ∂ρ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (y : List Bool) {U : Set (Bool → ℝ)} (hu : MeasurableSet U) :
    ∫⁻ p in U, categoricalWeight y p ∂ρ = splitUpdate ρ y U*∫⁻ p, categoricalWeight y p ∂ρ := by
  have h₁ := lintegral_categoricalWeight_mem_Ioo_zero h y
  rw [splitUpdate,weightedUpdate_apply h₁ hu,ENNReal.div_mul_cancel h₁.1.ne' h₁.2.ne]

theorem isProbabilityMeasure_splitUpdate (ρ : Measure (Bool → ℝ)) [IsProbabilityMeasure ρ]
    (y : List Bool) :
    IsProbabilityMeasure (splitUpdate ρ y) := by
  unfold splitUpdate
  infer_instance
attribute [instance] isProbabilityMeasure_splitUpdate

variable {ρ : List Bool → Measure (Bool → ℝ)} [∀ l, IsProbabilityMeasure (ρ l)] {n k : ℕ}

/-- The posterior law of one split vector. -/
def nodeUpdate (ρ : List Bool → Measure (Bool → ℝ)) (n : ℕ) (l : List Bool) : Kernel (TreeData n) (Bool → ℝ) where
  toFun y := splitUpdate (ρ l) (routedLabels y l)
  measurable' := by
    refine measurable_of_window (k := l.length+1) fun x y hy => ?_
    rw [routedLabels_window_eq hy (Nat.lt_succ_self _)]

theorem isMarkovKernel_nodeUpdate (ρ : List Bool → Measure (Bool → ℝ))
    [∀ l, IsProbabilityMeasure (ρ l)] (n : ℕ)
    (l : List Bool) : IsMarkovKernel (nodeUpdate ρ n l) :=
      ⟨fun _ => isProbabilityMeasure_splitUpdate (ρ l) _⟩
attribute [instance] isMarkovKernel_nodeUpdate

/-- The posterior of the tree: independent updated split vectors. -/
def nodePosterior (ρ : List Bool → Measure (Bool → ℝ)) [∀ l, IsProbabilityMeasure (ρ l)] (n : ℕ) :
    Kernel (TreeData n) SplitArray := independentKernel (nodeUpdate ρ n)

theorem nodePosterior_apply (y : TreeData n) :
    nodePosterior ρ n y = nodePrior fun l => splitUpdate (ρ l) (routedLabels y l) := rfl

theorem isMarkovKernel_nodePosterior (ρ : List Bool → Measure (Bool → ℝ))
    [∀ l, IsProbabilityMeasure (ρ l)] (n : ℕ) :
    IsMarkovKernel (nodePosterior ρ n) := by
  unfold nodePosterior
  infer_instance
attribute [instance] isMarkovKernel_nodePosterior

theorem isProbabilityMeasure_nodePrior (ρ : List Bool → Measure (Bool → ℝ))
    [∀ l, IsProbabilityMeasure (ρ l)] :
    IsProbabilityMeasure (nodePrior ρ) := by
  unfold nodePrior
  infer_instance
attribute [instance] isProbabilityMeasure_nodePrior

theorem nodePrior_interior (hρ : InteriorSplits ρ) : ∀ᵐ u ∂nodePrior ρ, ∀ l, (∀ i, 0 < u l i) ∧ ∑ i, u l i = 1 := by
  refine ae_all_iff.mpr fun l => ?_
  have h := measurePreserving_eval_infinitePi ρ l
  exact h.quasiMeasurePreserving.ae (hρ l)

theorem ae_node_window_likelihood_eq (hρ : InteriorSplits ρ) (x : TreeData n) (k : ℕ) :
    ∀ᵐ u ∂nodePrior ρ, binaryTreeExperiment n u (windowCell x k) =
      ∏ l ∈ shallowNodes Bool k, categoricalWeight (routedLabels x l) (u l) := by
  filter_upwards [nodePrior_interior hρ] with u hu
  have hf (l : List Bool) : OnFace (fun _ => 1) (u l) := by
    refine ⟨(hu l).2,fun i => ⟨((hu l).1 i).le,iff_of_true ((hu l).1 i) one_pos⟩⟩
  rw [windowCell_eq,binaryTreeExperiment,finiteExperiment_apply,Measure.pi_pi]
  simp_rw [← prod_eq_categoricalWeight]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_shallowNodes_eq_prod_range,dirichletTree,measure_splitTree_pathCell_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ => measure_nodeChoice_singleton_eq (hf _) _

theorem lintegral_restrict_nodePrior_eq (hρ : InteriorSplits ρ) (x : TreeData n)
    {U : List Bool → Set (Bool → ℝ)} (hu : ∀ l, MeasurableSet (U l)) (k : ℕ) :
    (∫⁻ u in Set.pi (shallowNodes Bool k : Set (List Bool)) U,
      binaryTreeExperiment n u (windowCell x k) ∂nodePrior ρ) =
    nodePosterior ρ n x (Set.pi (shallowNodes Bool k : Set (List Bool)) U) *
      (binaryTreeExperiment n ∘ₘ nodePrior ρ) (windowCell x k) := by
  let S := shallowNodes Bool k
  let f := fun l => categoricalWeight (routedLabels x l)
  have hf (l) : Measurable (f l) := measurable_categoricalWeight _
  have hh := ae_node_window_likelihood_eq hρ x k
  rw [Measure.bind_apply (measurableSet_windowCell x k) (binaryTreeExperiment n).aemeasurable,
    lintegral_congr_ae (ae_restrict_of_ae hh),lintegral_congr_ae hh,nodePosterior_apply]
  unfold nodePrior
  rw [Measure.infinitePi_pi _ (fun i _ => hu i)]
  change (∫⁻ u in Set.pi (S : Set (List Bool)) U, ∏ i ∈ S, f i (u i) ∂Measure.infinitePi ρ) =
    _ * ∫⁻ u, ∏ i ∈ S, f i (u i) ∂Measure.infinitePi ρ
  rw [lintegral_product_box ρ S hu hf,lintegral_coordinate_product ρ S hf,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => splitUpdate_integral_eq (hρ i) _ (hu i)

theorem measure_nodePosterior_pi_eq {x y : TreeData n} (hy : y ∈ windowCell x k)
    {U : List Bool → Set (Bool → ℝ)} (hu : ∀ l, MeasurableSet (U l)) :
    nodePosterior ρ n y (Set.pi (shallowNodes Bool k : Set (List Bool)) U) =
      nodePosterior ρ n x (Set.pi (shallowNodes Bool k : Set (List Bool)) U) := by
  rw [nodePosterior_apply,nodePosterior_apply,nodePrior,nodePrior,Measure.infinitePi_pi _ (fun i _ => hu i),
    Measure.infinitePi_pi _ (fun i _ => hu i)]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hl : i.length < k := by simpa [shallowNodes] using hi
  rw [routedLabels_window_eq hy hl]

/-- Conjugacy for arbitrary independent split laws. -/
theorem nodePosterior_isPosterior (hρ : InteriorSplits ρ) (n : ℕ) :
    IsPosterior (nodePrior ρ) (binaryTreeExperiment n) (nodePosterior ρ n) := by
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
    preimage_swap_prod,Measure.compProd_apply_prod hb hm,he,lintegral_restrict_nodePrior_eq hρ x hU
      k,
    ← setLIntegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with y hy using measure_nodePosterior_pi_eq hy hU

end NonparametricBayes

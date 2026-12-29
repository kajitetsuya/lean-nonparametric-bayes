/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WindowLikelihood

/-! # Factoring weighted cylinder integrals over nodes
GV (2017), Theorem 3.21, pp. 49–50. Empty nodes retain their
original law. The finite-window predictive weight cancels
without any division by a mass at an exact infinite data vector.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem lintegral_product_box {I B : Type*} [MeasurableSpace B]
    (μ : I → Measure B) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset I)
    {U : I → Set B} (hu : ∀ i, MeasurableSet (U i))
    {f : I → B → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ u in Set.pi (S : Set I) U, ∏ i ∈ S, f i (u i) ∂Measure.infinitePi μ) =
      ∏ i ∈ S, ∫⁻ p in U i, f i p ∂μ i := by
  let g := fun i => (U i).indicator (f i)
  have hm (i) : Measurable (g i) := (hf i).indicator (hu i)
  rw [← lintegral_indicator (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => hu i))]
  refine Eq.trans (b := ∫⁻ u, ∏ i ∈ S, g i (u i) ∂Measure.infinitePi μ) (lintegral_congr ?_) ?_
  · intro u
    by_cases hx : u ∈ Set.pi (S : Set I) U
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i hi => (indicator_of_mem (hx i hi) (f i)).symm
    rw [indicator_of_notMem hx]
    change ¬ ∀ i ∈ S, u i ∈ U i at hx
    push Not at hx
    obtain ⟨i,hi,hxi⟩ := hx
    exact (Finset.prod_eq_zero hi (indicator_of_notMem hxi (f i))).symm
  rw [lintegral_coordinate_product μ S hm]
  exact Finset.prod_congr rfl fun i _ => lintegral_indicator (hu i) _

theorem dirichlet_label_integral {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i)
    (y : List Bool) {U : Set (Bool → ℝ)} (hu : MeasurableSet U) :
    (∫⁻ p in U, categoricalWeight y p ∂dirichletLaw a) =
      dirichletLaw (fun i => a i + y.count i) U *
        ∫⁻ p, categoricalWeight y p ∂dirichletLaw a := by
  obtain ⟨c,_,h⟩ := exists_dirichlet_weighted_list a y (fun i _ => ha i)
  have he : (∫⁻ p, categoricalWeight y p ∂dirichletLaw a) = c := by
    simpa using h (fun _ => 1) measurable_const
  rw [he,← lintegral_indicator hu]
  have hh := h (U.indicator 1) (measurable_const.indicator hu)
  rw [lintegral_indicator_one hu] at hh
  refine Eq.trans (lintegral_congr ?_) hh
  intro p
  by_cases hp : p ∈ U <;> simp [hp]

variable {a : List Bool → Bool → ℝ≥0} {n k : ℕ}

theorem lintegral_restrict_treePrior_eq (ha : ∀ l i, 0 < a l i) (x : TreeData n)
    {U : List Bool → Set (Bool → ℝ)} (hu : ∀ l, MeasurableSet (U l)) (k : ℕ) :
    (∫⁻ u in Set.pi (shallowNodes Bool k : Set (List Bool)) U,
      binaryTreeExperiment n u (windowCell x k) ∂treePrior a) =
    updatedTree a n x (Set.pi (shallowNodes Bool k : Set (List Bool)) U) *
      (binaryTreeExperiment n ∘ₘ treePrior a) (windowCell x k) := by
  let S := shallowNodes Bool k
  let μ := fun l : List Bool => dirichletLaw (a l)
  let f := fun l => categoricalWeight (routedLabels x l)
  have hf (l) : Measurable (f l) := measurable_categoricalWeight _
  have hh := ae_tree_window_likelihood_eq ha x k
  rw [Measure.bind_apply (measurableSet_windowCell x k) (binaryTreeExperiment n).aemeasurable,
    lintegral_congr_ae (ae_restrict_of_ae hh),lintegral_congr_ae hh,updatedTree_apply]
  unfold treePrior
  rw [Measure.infinitePi_pi _ (fun i _ => hu i)]
  change (∫⁻ u in Set.pi (S : Set (List Bool)) U, ∏ i ∈ S, f i (u i) ∂Measure.infinitePi μ) =
    _ * ∫⁻ u, ∏ i ∈ S, f i (u i) ∂Measure.infinitePi μ
  rw [lintegral_product_box μ S hu hf,lintegral_coordinate_product μ S hf,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    dirichlet_label_integral (a := a i) (ha i) _ (hu i)

theorem updatedTree_window_eq (a : List Bool → Bool → ℝ≥0) {x y : TreeData n} (hy : y ∈ windowCell x k)
    {U : List Bool → Set (Bool → ℝ)} (hu : ∀ l, MeasurableSet (U l)) :
    updatedTree a n y (Set.pi (shallowNodes Bool k : Set (List Bool)) U) =
      updatedTree a n x (Set.pi (shallowNodes Bool k : Set (List Bool)) U) := by
  rw [updatedTree_apply,updatedTree_apply,treePrior,treePrior,Measure.infinitePi_pi _ (fun i _ => hu i),
    Measure.infinitePi_pi _ (fun i _ => hu i)]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hl : i.length < k := by simpa [shallowNodes] using hi
  have he : updatedNodeShape a y i = updatedNodeShape a x i := by
    funext j
    rw [updatedNodeShape,updatedNodeShape,routedLabels_window_eq hy hl]
  rw [he]

end NonparametricBayes

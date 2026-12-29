/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeKernel
public import NonparametricBayes.Posterior.Update
public import NonparametricBayes.Dirichlet.DirichletBeta
public import NonparametricBayes.Dirichlet.DirichletMoments

/-! # Random trees with Dirichlet split vectors
GV (2017), Definition 3.20 and (3.21), pp. 48–49.
Any order factors along a branch. The binary case has the beta
splits of the definition. Larger finite alphabets can have zero
shape on specific children.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem lintegral_coordinate_product {I B : Type*} [MeasurableSpace B]
    (μ : I → Measure B) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset I) {f : I → B → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i ∈ s, f i (x i) ∂Measure.infinitePi μ) =
      ∏ i ∈ s, ∫⁻ b, f i b ∂μ i := by
  let F := fun x : s → B => ∏ i : s, f i (x i)
  have hm : Measurable F :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have he (x : I → B) : (∏ i ∈ s, f i (x i)) = F (s.restrict x) := by
    simp [F,Finset.univ_eq_attach]
  simp_rw [he]
  rw [lintegral_restrict_infinitePi μ hm]
  unfold F
  rw [lintegral_pi_prod (P := fun i : s => μ i) (f := fun i => f i) (fun i => hf i),
    Finset.univ_eq_attach,Finset.prod_attach s (fun i => ∫⁻ x, f i x ∂μ i)]

variable {A B : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B]

def splitTree (K : List A → Kernel B A) [∀ l, IsMarkovKernel (K l)] :
    Kernel (List A → B) (ℕ → A) :=
  treeKernel (fun l => (K l).comap (Function.eval l) (measurable_pi_apply l))

instance isMarkovKernel_splitTree (K : List A → Kernel B A) [∀ l, IsMarkovKernel (K l)] :
    IsMarkovKernel (splitTree K) := by unfold splitTree;infer_instance

theorem measure_splitTree_pathCell_eq_prod_range (K : List A → Kernel B A)
    [∀ l, IsMarkovKernel (K l)]
    (u : List A → B) (x : ℕ → A) (n : ℕ) :
    splitTree K u (pathCell x n) =
      ∏ i ∈ Finset.range n, K (pathNode x i) (u (pathNode x i)) {x i} :=
  measure_treeKernel_pathCell_eq_prod_range _ _ _ _

theorem lintegral_infinitePi_eq_prod_range (K : List A → Kernel B A) [∀ l, IsMarkovKernel (K l)]
    (μ : List A → Measure B) [∀ l, IsProbabilityMeasure (μ l)]
    (x : ℕ → A) (n k : ℕ) :
    (∫⁻ u, splitTree K u (pathCell x n)^k ∂Measure.infinitePi μ) =
      ∏ i ∈ Finset.range n, ∫⁻ b, K (pathNode x i) b {x i} ^ k ∂μ (pathNode x i) := by
  classical
  let f := fun (l : List A) b => K l b {x l.length} ^ k
  have hf (l) : Measurable (f l) := ((K l).measurable_coe (measurableSet_singleton _)).pow_const _
  have he := lintegral_coordinate_product μ ((Finset.range n).image (pathNode x)) hf
  simp_rw [Finset.prod_image (pathNode_injective x).injOn,f,length_pathNode_eq] at he
  simp_rw [measure_splitTree_pathCell_eq_prod_range,← Finset.prod_pow]
  exact he

section Finite
variable [Fintype A] [Nonempty A]

def nodeChoice (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : Kernel (A → ℝ) A :=
  updateKernel Measure.count (fun p i => ENNReal.ofReal (p i))
    (measurable_from_prod_countable_left (fun i => (measurable_pi_apply i).ennreal_ofReal))
    (Kernel.const _ (Measure.dirac (Classical.arbitrary A)))

instance isMarkovKernel_nodeChoice :
    IsMarkovKernel (nodeChoice A) := by unfold nodeChoice;infer_instance

omit [Countable A] in
theorem measure_nodeChoice_singleton_eq {a : A → ℝ≥0} {p : A → ℝ} (hp : OnFace a p) (i : A) :
    nodeChoice A p {i} = ENNReal.ofReal (p i) := by
  have hz : (∫⁻ j, ENNReal.ofReal (p j) ∂Measure.count) = 1 := by
    rw [lintegral_count,tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp.2 i).1),
      hp.1,ENNReal.ofReal_one]
  rw [nodeChoice,updateKernel_apply,
    weightedUpdate_apply (show (∫⁻ j, ENNReal.ofReal (p j) ∂Measure.count) ∈ Ioo (0:ℝ≥0∞) ∞ by
      rw [hz];exact ⟨zero_lt_one,ENNReal.one_lt_top⟩) (measurableSet_singleton i),
    hz,div_one,lintegral_singleton,Measure.count_singleton,mul_one]

omit [Countable A] in
theorem nodeChoice_moment_eq {a : A → ℝ≥0} (ha : ∃ i, 0 < a i) (i : A) (k : ℕ) :
    (∫⁻ p, nodeChoice A p {i} ^ k ∂dirichletLaw a) =
      ∫⁻ p, ENNReal.ofReal (p i)^k ∂dirichletLaw a := by
  refine lintegral_congr_ae ?_
  filter_upwards [dirichletLaw_onFace ha] with p hp
  rw [measure_nodeChoice_singleton_eq hp]

end Finite

end NonparametricBayes

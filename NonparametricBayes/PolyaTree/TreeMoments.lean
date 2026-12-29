/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitTree
public import Mathlib.Probability.Independence.InfinitePi

/-! # Cell moments of a Dirichlet tree
GV (2017), Definition 3.20, (3.21), pp. 48–49.
The base is allowed to vary over all nodes. Null children have
zero mass and the whole split vector may live on a proper face.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {A : Type*} [Fintype A]

def treePrior (a : List A → A → ℝ≥0) := Measure.infinitePi (fun l => dirichletLaw (a l))

instance isProbabilityMeasure_treePrior (a : List A → A → ℝ≥0) :
    IsProbabilityMeasure (treePrior a) := by
  unfold treePrior;infer_instance

theorem map_treePrior_eq_betaMeasure (a : List A → A → ℝ≥0) (l : List A) (i : A)
    (hi : 0 < a l i) {b : ℝ≥0} (hb : 0 < b) (h : ∑ j, a l j = a l i + b) :
    (treePrior a).map (fun u => u l i) = betaMeasure (a l i) b := by
  unfold treePrior
  rw [show (fun u : List A → A → ℝ => u l i) = (fun p : A → ℝ => p i) ∘
    (fun u : List A → A → ℝ => u l) from rfl,
    ← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
    Measure.infinitePi_map_eval,map_dirichletLaw_eq_betaMeasure _ i hi hb h]

def splitMean (a : A → ℝ≥0) (i : A) :=
  (a i : ℝ≥0∞) / ((∑ j, a j : ℝ≥0) : ℝ≥0∞)

def splitSecond (a : A → ℝ≥0) (i : A) :=
  ((a i:ℝ≥0∞)+1) * a i /
    (((∑ j, a j : ℝ≥0) : ℝ≥0∞) * (((∑ j, a j : ℝ≥0) : ℝ≥0∞)+1))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

def dirichletTree (A : Type*) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] :=
  splitTree (fun _ : List A => nodeChoice A)

instance isMarkovKernel_dirichletTree : IsMarkovKernel (dirichletTree A) := by
  unfold dirichletTree;infer_instance

theorem lintegral_dirichletLaw_eq_splitMean {a : A → ℝ≥0} (ha : ∃ i, 0 < a i) (i : A) :
    (∫⁻ p, nodeChoice A p {i} ^ 1 ∂dirichletLaw a) = splitMean a i := by
  have hn : ((∑ j, a j : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have hp := Finset.sum_pos' (s := Finset.univ) (f := a)
      (fun _ _ => zero_le) (by obtain ⟨j,hj⟩ := ha; exact ⟨j,Finset.mem_univ _,hj⟩)
    exact_mod_cast hp.ne'
  rw [nodeChoice_moment_eq ha,splitMean,← dirichlet_mean_mul_eq a i,
    ENNReal.mul_div_cancel_right hn ENNReal.coe_ne_top]
  simp

theorem lintegral_dirichletLaw_eq_splitSecond {a : A → ℝ≥0} (ha : ∃ i, 0 < a i) (i : A) :
    (∫⁻ p, nodeChoice A p {i} ^ 2 ∂dirichletLaw a) = splitSecond a i := by
  classical
  have hp := Finset.sum_pos' (s := Finset.univ) (f := a)
    (fun _ _ => zero_le) (by obtain ⟨j,hj⟩ := ha; exact ⟨j,Finset.mem_univ _,hj⟩)
  have hn : ((∑ j, a j : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have he := lintegral_dirichletLaw_eq_update a i i
  rw [Function.update_self,ENNReal.coe_add,ENNReal.coe_one,mul_assoc] at he
  have ht : ((∑ j, a j : ℝ≥0) : ℝ≥0∞) + 1 ≠ 0 := by positivity
  rw [nodeChoice_moment_eq ha,splitSecond,← he,ENNReal.mul_div_cancel_right (mul_ne_zero hn ht)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (by finiteness))]
  simp only [sq]

theorem dirichletTree_mean_eq {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    (x : ℕ → A) (n : ℕ) :
    (∫⁻ u, dirichletTree A u (pathCell x n) ∂treePrior a) =
      ∏ i ∈ Finset.range n, splitMean (a (pathNode x i)) (x i) := by
  have h :=
      lintegral_infinitePi_eq_prod_range (fun _ : List A => nodeChoice A)
        (fun l => dirichletLaw (a l)) x n 1
  simp_rw [lintegral_dirichletLaw_eq_splitMean (ha _),pow_one] at h
  exact h

theorem dirichletTree_second_eq {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    (x : ℕ → A) (n : ℕ) :
    (∫⁻ u, dirichletTree A u (pathCell x n)^2 ∂treePrior a) =
      ∏ i ∈ Finset.range n, splitSecond (a (pathNode x i)) (x i) := by
  have h :=
      lintegral_infinitePi_eq_prod_range (fun _ : List A => nodeChoice A)
        (fun l => dirichletLaw (a l)) x n 2
  simp_rw [lintegral_dirichletLaw_eq_splitSecond (ha _)] at h
  exact h

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem ae_onFace_treePrior {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i) :
    ∀ᵐ u ∂treePrior a, ∀ l, OnFace (a l) (u l) :=
  ae_all_iff.mpr fun l => (measurePreserving_eval_infinitePi (fun j => dirichletLaw (a j)) l).quasiMeasurePreserving.ae (dirichletLaw_onFace (ha l))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem iIndepFun_treePrior (a : List A → A → ℝ≥0) (i : A) :
    iIndepFun (fun l (u : List A → A → ℝ) => u l i) (treePrior a) :=
  iIndepFun_infinitePi (P := fun l => dirichletLaw (a l)) (X := fun _ p => p i)
    (fun _ => measurable_pi_apply i)

theorem ae_measure_dirichletTree_pathCell_eq {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i) :
    ∀ᵐ u ∂treePrior a, ∀ (x : ℕ → A) (n : ℕ),
      dirichletTree A u (pathCell x (n+1)) =
        dirichletTree A u (pathCell x n) * ENNReal.ofReal (u (pathNode x n) (x n)) := by
  filter_upwards [ae_onFace_treePrior ha] with u hu
  intro x n
  rw [dirichletTree,measure_splitTree_pathCell_eq_prod_range,
      measure_splitTree_pathCell_eq_prod_range,Finset.prod_range_succ,measure_nodeChoice_singleton_eq (hu _)]

theorem dirichletTree_ratio {a : List A → A → ℝ≥0} (ha : ∀ l i, 0 < a l i) :
    ∀ᵐ u ∂treePrior a, ∀ (x : ℕ → A) (n : ℕ),
      0 < dirichletTree A u (pathCell x n) ∧
      dirichletTree A u (pathCell x (n+1)) / dirichletTree A u (pathCell x n) =
        ENNReal.ofReal (u (pathNode x n) (x n)) := by
  have hp (l) : ∃ i, 0 < a l i := ⟨_,ha l (Classical.arbitrary A)⟩
  filter_upwards [ae_onFace_treePrior hp,ae_measure_dirichletTree_pathCell_eq hp] with u hu hs
  intro x n
  have hh (k) : dirichletTree A u (pathCell x k) ≠ 0 := by
    induction k with
    | zero => simp [pathCell]
    | succ k ih =>
      rw [hs]
      exact mul_ne_zero ih (ENNReal.ofReal_pos.mpr (((hu _).2 _).2.mpr (ha _ _))).ne'
  refine ⟨pos_iff_ne_zero.mpr (hh n),?_⟩
  rw [hs,mul_comm,ENNReal.mul_div_cancel_right (hh n) (measure_ne_top _ _)]

end NonparametricBayes

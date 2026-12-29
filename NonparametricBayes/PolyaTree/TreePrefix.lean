/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeMoments
public import NonparametricBayes.Dirichlet.FaceSupport
public import Mathlib.Data.Set.Finite.List

/-! # Simultaneous lower approximation at every finite tree level
GV (2017), (7.1) and Theorem 7.1, pp. 165–166.
A target can vanish on entire branches. The event on split
vectors only imposes open constraints on positive target entries.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
variable {A : Type*} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    {P : Measure (ℕ → A)} [IsProbabilityMeasure P]

theorem path_transition_exists (P : Measure (ℕ → A)) [IsProbabilityMeasure P] :
    ∃ v : List A → A → ℝ, (∀ l i, 0 ≤ v l i) ∧ (∀ l, ∑ i, v l i = 1) ∧
      ∀ (x : ℕ → A) (n : ℕ), P (pathCell x n) * ENNReal.ofReal (v (pathNode x n) (x n)) =
        P (pathCell x (n+1)) := by
  classical
  let D := fun l : List A => {x : ℕ → A | pathNode x l.length = l}
  let M := fun l => if P (D l) = 0 then P else (P (D l))⁻¹ • P.restrict (D l)
  have hM (l) : IsProbabilityMeasure (M l) := by
    unfold M
    split_ifs with h
    · infer_instance
    exact ⟨by rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩
  let B := fun (n : ℕ) (i : A) => {x : ℕ → A | x n = i}
  have hm (n i) : MeasurableSet (B n i) := (show Measurable (fun x : ℕ → A => x n) from measurable_pi_apply n) (measurableSet_singleton i)
  refine ⟨fun l i => (M l).real (B l.length i),fun _ _ => measureReal_nonneg,?_,?_⟩
  · intro l
    rw [show (∑ i, (M l).real (B l.length i)) = (∑ i, M l (B l.length i)).toReal from
      (ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)).symm]
    have he : (∑ i, M l (B l.length i)) = M l ((Function.eval l.length) ⁻¹' (↑(Finset.univ : Finset A) : Set A)) :=
      sum_measure_preimage_singleton (μ := M l) Finset.univ (f := Function.eval l.length)
        (fun i _ => hm l.length i)
    rw [he]
    simp
  intro x n
  have hd : D (pathNode x n) = pathCell x n := by
    ext y
    simp only [D,length_pathNode_eq,pathCell_iff,mem_ofPred_eq]
  have he : B n (x n) ∩ pathCell x n = pathCell x (n+1) := by
    ext y
    rw [mem_inter_iff,pathCell_iff,pathCell_iff,pathNode,pathNode,List.cons.injEq]
    rfl
  simp only [length_pathNode_eq]
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hz : P (pathCell x n) = 0
  · rw [hz,zero_mul,← he]
    exact (measure_mono_null inter_subset_right hz).symm
  simp only [M,hd,ite_eq_right hz,smul_apply,smul_eq_mul,
    Measure.restrict_apply (hm _ _),he]
  rw [← mul_assoc,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_mul]

variable [Nonempty A]

def aboveFraction (v : A → ℝ) (c : ℝ) :=
  {p : A → ℝ | ∀ i, 0 < v i → c * v i < p i}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem aboveFraction_open (v : A → ℝ) (c : ℝ) : IsOpen (aboveFraction v c) := by
  simp only [aboveFraction,Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : 0 < v i
  · simpa [h] using (isOpen_lt (continuous_const (y := c*v i)) (continuous_apply i) :
      IsOpen {p : A → ℝ | c*v i < p i})
  simp [h]

def shallowNodes (A : Type*) [Fintype A] (n : ℕ) := (List.finite_length_lt A n).toFinset

theorem exists_tree_head_event {a : List A → A → ℝ≥0} (ha : ∀ l i, 0 < a l i)
    (P : Measure (ℕ → A)) [IsProbabilityMeasure P] (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : List A → Set (A → ℝ), (∀ l, MeasurableSet (U l)) ∧
      0 < treePrior a (Set.pi (shallowNodes A m : Set (List A)) U) ∧
      ∀ᵐ u ∂treePrior a, u ∈ Set.pi (shallowNodes A m : Set (List A)) U →
        ∀ x, ENNReal.ofReal (Real.exp (-δ)) * P (pathCell x m) ≤
          dirichletTree A u (pathCell x m) := by
  classical
  obtain ⟨v,hv,hs,he⟩ := path_transition_exists P
  let c := Real.exp (-δ/(m+1))
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  let U := fun l => aboveFraction (v l) c
  have hm (l) : MeasurableSet (U l) := (aboveFraction_open _ _).measurableSet
  have hU (l) : 0 < dirichletLaw (a l) (U l) := by
    refine dirichletLaw_positive_nhds (hv l) (hs l) (fun i hi => False.elim ((ha l i).ne' hi))
      ((aboveFraction_open _ _).mem_nhds ?_)
    exact fun i hi => mul_lt_of_lt_one_left hi hc
  refine ⟨U,hm,?_,?_⟩
  · rw [treePrior, Measure.infinitePi_pi _ (fun i _ => hm i)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hU i).ne')
  have ha' (l) : ∃ i, 0 < a l i := ⟨_,ha l (Classical.arbitrary A)⟩
  filter_upwards [ae_measure_dirichletTree_pathCell_eq ha'] with u hu
  intro hu' x
  have hbound (k : ℕ) (hk : k ≤ m) :
      ENNReal.ofReal c ^ k * P (pathCell x k) ≤ dirichletTree A u (pathCell x k) := by
    induction k with
    | zero => simp [pathCell]
    | succ k ih =>
      have hj : pathNode x k ∈ shallowNodes A m := by
        simp [shallowNodes,length_pathNode_eq,show k < m from hk]
      have ht : ENNReal.ofReal c * ENNReal.ofReal (v (pathNode x k) (x k)) ≤
          ENNReal.ofReal (u (pathNode x k) (x k)) := by
        rw [← ENNReal.ofReal_mul' (hv _ _)]
        by_cases hz : 0 < v (pathNode x k) (x k)
        · exact ENNReal.ofReal_le_ofReal (hu' _ hj _ hz).le
        rw [le_antisymm (not_lt.mp hz) (hv _ _),mul_zero,ENNReal.ofReal_zero]
        exact bot_le
      rw [hu, pow_succ,← he x k]
      refine le_trans (le_of_eq ?_) (mul_le_mul' (ih (by omega)) ht)
      ac_rfl
  refine le_trans (mul_le_mul' ?_ le_rfl) (hbound m le_rfl)
  unfold c
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_natCast_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  field_simp
  linarith

end NonparametricBayes

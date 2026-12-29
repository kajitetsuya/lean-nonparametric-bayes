/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitTree
public import NonparametricBayes.PolyaTree.TreePrefix
public import NonparametricBayes.PolyaTree.SplitInverse

/-! # Factor out a prefix event from a tail moment
GV (2017), Theorem 7.1, pp. 165–166. The event can depend on
every split before the selected depth, while only a single
branch is used for the reciprocal moment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem lintegral_product_off_box {I B : Type*} [MeasurableSpace B]
    (μ : I → Measure B) [∀ i, IsProbabilityMeasure (μ i)]
    {S T : Finset I} (hd : Disjoint S T)
    {U : I → Set B} (hU : ∀ i, MeasurableSet (U i))
    {g : I → B → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    (∫⁻ u in Set.pi (S : Set I) U, ∏ i ∈ T, g i (u i) ∂Measure.infinitePi μ) =
      Measure.infinitePi μ (Set.pi (S : Set I) U) * ∏ i ∈ T, ∫⁻ b, g i b ∂μ i := by
  classical
  let f := fun i => if i ∈ S then (U i).indicator (fun _ => (1:ℝ≥0∞)) else g i
  have hm (i) : Measurable (f i) := by
    unfold f
    split
    · exact measurable_const.indicator (hU i)
    exact hg i
  have he := lintegral_coordinate_product μ (S ∪ T) hm
  have ht (u : I → B) : (∏ i ∈ S ∪ T, f i (u i)) =
      (Set.pi (S : Set I) U).indicator (fun v => ∏ i ∈ T, g i (v i)) u := by
    rw [Finset.prod_union hd]
    have hv : (∏ i ∈ T, f i (u i)) = ∏ i ∈ T, g i (u i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [show f i = g i from ite_eq_right (Finset.disjoint_right.mp hd hi)]
    rw [hv]
    by_cases hu : u ∈ Set.pi (S : Set I) U
    · rw [indicator_of_mem hu]
      have ho : (∏ i ∈ S, f i (u i)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [f,ite_eq_left hi,indicator_of_mem (hu i hi)]
      rw [ho,one_mul]
    rw [indicator_of_notMem hu]
    change ¬ ∀ i ∈ S, u i ∈ U i at hu
    push Not at hu
    obtain ⟨i,hi,hi'⟩ := hu
    have hz : f i (u i) = 0 := by simp only [f,ite_eq_left hi,indicator_of_notMem hi']
    rw [Finset.prod_eq_zero hi hz,zero_mul]
  simp_rw [ht] at he
  rw [lintegral_indicator (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => hU i)),
    Finset.prod_union hd] at he
  rw [he, Measure.infinitePi_pi _ (fun i _ => hU i)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
  · intro i hi
    simp only [f,ite_eq_left hi,lintegral_indicator (hU i),setLIntegral_const,one_mul]
  · intro i hi
    rw [show f i = g i from ite_eq_right (Finset.disjoint_right.mp hd hi)]

variable {A : Type*} [Fintype A] [Nonempty A]

def inverseBranch (u : List A → A → ℝ) (x : ℕ → A) (m n : ℕ) :=
  ∏ i ∈ Finset.Ico m n, ((Fintype.card A : ℝ≥0∞) *
    ENNReal.ofReal (u (pathNode x i) (x i)))⁻¹

omit [Nonempty A] in
theorem inverseBranch_mean_le {r : ℕ → ℝ≥0} {m n : ℕ}
    (hr : ∀ i ≥ m, 2 ≤ r i)
    {U : List A → Set (A → ℝ)} (hU : ∀ l, MeasurableSet (U l)) (x : ℕ → A) :
    let ν := treePrior (fun (l : List A) (_ : A) => r l.length)
    let E := Set.pi (shallowNodes A m : Set (List A)) U
    (∫⁻ u in E, inverseBranch u x m n ∂ν) ≤
      ν E * ENNReal.ofReal (Real.exp (∑ i ∈ Finset.Ico m n, 2 / (r i:ℝ))) := by
  classical
  intro ν E
  let T := (Finset.Ico m n).image (pathNode x)
  have hd : Disjoint (shallowNodes A m) T := by
    apply Finset.disjoint_right.mpr
    intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    simpa only [shallowNodes,Set.Finite.mem_toFinset,mem_ofPred_eq,length_pathNode_eq,not_lt]
      using (Finset.mem_Ico.mp hi).1
  let g := fun (l : List A) (b : A → ℝ) => ((Fintype.card A:ℝ≥0∞)*ENNReal.ofReal (b (x l.length)))⁻¹
  have hg (l) : Measurable (g l) := by unfold g;fun_prop
  have he := lintegral_product_off_box
    (fun l : List A => dirichletLaw (fun _ : A => r l.length)) hd hU hg
  unfold T at he
  simp_rw [Finset.prod_image (pathNode_injective x).injOn,g,length_pathNode_eq] at he
  refine le_trans (le_of_eq he) (mul_le_mul' le_rfl ?_)
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_le_prod fun i hi => lintegral_dirichletLaw_le _ (hr i (Finset.mem_Ico.mp hi).1)

end NonparametricBayes

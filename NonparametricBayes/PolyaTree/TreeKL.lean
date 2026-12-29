/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BranchRatio
public import NonparametricBayes.PolyaTree.TreeShapes
public import NonparametricBayes.Mixture.InducedSupport

/-! # KL support of a symmetric Dirichlet tree
GV (2017), Theorem 7.1, pp. 165–166. All positive
level parameters with summable reciprocals are allowed, with
any finite nonempty alphabet. Frequencies are indexed by the
depth of the parent node, starting at zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open Hellinger

theorem eventually_reciprocal_tail_le {r : ℕ → ℝ≥0} (hr : ∀ n, 0 < r n)
    (hs : Summable (fun n => (r n:ℝ)⁻¹)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, (∀ i ≥ m, 2 ≤ r i) ∧
      ∀ n ≥ m, (∑ i ∈ Finset.Ico m n, 2/(r i:ℝ)) ≤ ε := by
  have hm : ∀ᶠ i in atTop, 2 ≤ r i := by
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with i hi
    have ht : 0 < (r i:ℝ) := by exact_mod_cast hr i
    change (r i:ℝ)⁻¹ < 1/2 at hi
    rw [inv_eq_one_div] at hi
    exact_mod_cast (one_div_lt_one_div ht (by norm_num : (0:ℝ)<2)).mp hi |>.le
  let b := fun n => 2/(r n:ℝ)
  have hb : Summable b := by simpa only [b,div_eq_mul_inv] using hs.mul_left 2
  obtain ⟨k,hk⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_ge_atTop k,hb.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (sub_lt_self (∑' i, b i) he))] with m hm' h
  refine ⟨fun i hi => hk i (hm'.trans hi),?_⟩
  intro n hn
  have hu := hb.sum_le_tsum (Finset.range n) (fun i _ => by unfold b; positivity)
  rw [← Finset.sum_range_add_sum_Ico b hn] at hu
  change ∑ i ∈ Finset.Ico m n, b i ≤ ε
  linarith

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ → ℝ≥0} {P : Measure (ℕ → A)} [IsProbabilityMeasure P]

/-- The tree prior with symmetric Dirichlet splits whose parameter depends only on the depth. -/
def symmetricTreePrior (A : Type*) [Fintype A] (r : ℕ → ℝ≥0) :=
  treePrior (fun (l : List A) (_ : A) => r l.length)

instance isProbabilityMeasure_symmetricTreePrior :
    IsProbabilityMeasure (symmetricTreePrior A r) := by
  unfold symmetricTreePrior;infer_instance

theorem ae_absolutelyContinuous_symmetricTree (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A]
    [MeasurableSingletonClass A] (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹)) :
    ∀ᵐ u ∂symmetricTreePrior A r, dirichletTree A u ≪ uniformPaths A := by
  obtain ⟨f,_,hf⟩ := tree_density_of_shapes (a := fun (l : List A) (_ : A) => r l.length)
    (fun l => ⟨Classical.arbitrary A,hr _⟩) (r := fun n => (r n:ℝ)) (fun i => by exact_mod_cast hr i)
    hs (K := 0) le_rfl (by simp)
  filter_upwards [hf] with u hu
  rw [← hu]
  exact withDensity_absolutelyContinuous _ _

theorem symmetricTree_kl_support (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹)) (hp : FiniteKL P (uniformPaths A)) :
    HasKLSupport P (dirichletTree A) (symmetricTreePrior A r) := by
  have hk := ae_absolutelyContinuous_symmetricTree A hr hs
  refine path_support_of_inverse hp hk (c := pathScale A)
    (fun n => (pathScale_mem_Ioo_zero A n).2.ne) uniformPaths_cell_eq_one ?_
  intro δ hd
  let ε := Real.log (1+δ)/3
  have hε : 0 < ε := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hb : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε) < ENNReal.ofReal (1+δ) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
      ENNReal.ofReal_lt_ofReal_iff (by positivity),← Real.lt_log_iff_exp_lt (by positivity)]
    unfold ε at *
    linarith
  apply Eventually.frequently
  filter_upwards [eventually_reciprocal_tail_le hr hs hε] with m hm
  obtain ⟨U,hU,hpos,hlo⟩ := exists_tree_head_event
    (a := fun (l : List A) (_ : A) => r l.length) (fun l _ => hr _) P m hε
  have ht : Measurable (fun x => pathScale A m * P (pathCell x m)) :=
    measurable_const.mul ((cell_mass_measurable P m).mono ((pathFiltration A).le _) le_rfl)
  refine ⟨Set.pi (shallowNodes A m : Set (List A)) U,_,MeasurableSet.pi
    (Finset.countable_toSet _) (fun _ _ => hU _),hpos,hb,?_⟩
  refine tree_reciprocal_le hr hm.1 hm.2 hU (absolutelyContinuous_finiteKL hp)
    (s := fun _ x => pathScale A m * P (pathCell x m)) (ht.comp measurable_snd)
    (fun _ _ => ENNReal.mul_ne_top (pathScale_mem_Ioo_zero A m).2.ne (measure_ne_top _ _))
    ENNReal.ofReal_ne_top hk ?_
  filter_upwards [hlo] with u hu
  intro hu' x
  rw [mul_left_comm]
  apply mul_le_mul' le_rfl
  have hi := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp ε))) (hu hu' x)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,ENNReal.ofReal_one,one_mul] at hi
  exact hi

end NonparametricBayes

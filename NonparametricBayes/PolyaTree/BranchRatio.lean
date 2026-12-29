/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BranchInverse
public import NonparametricBayes.PolyaTree.TreeDensity
public import NonparametricBayes.PolyaTree.PathFatou

/-! # Passing reciprocal branch bounds to a Dirichlet tree
GV (2017), Theorem 7.1, pp. 165–166. The comparison density
can itself depend on the random prefix. All changes of order
involve only cell masses, prior to passing to a limit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

def pathScale (A : Type*) [Fintype A] (n : ℕ) := (Fintype.card A:ℝ≥0∞)^n

theorem pathScale_mem_Ioo_zero (A : Type*) [Fintype A] [Nonempty A] (n : ℕ) :
    pathScale A n ∈ Ioo (0:ℝ≥0∞) ∞ := by
  unfold pathScale
  exact ⟨pos_iff_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero (α := A)))),
    by finiteness⟩

theorem ae_pathScale_eq_pathScale {a : List A → A → ℝ≥0} (ha : ∀ l i, 0 < a l i)
    {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ u ∂treePrior a, ∀ x : ℕ → A,
      pathScale A n * dirichletTree A u (pathCell x n) * inverseBranch u x m n =
        pathScale A m * dirichletTree A u (pathCell x m) := by
  have ha' (l) : ∃ i, 0 < a l i := ⟨_,ha l (Classical.arbitrary A)⟩
  filter_upwards [ae_onFace_treePrior ha',ae_measure_dirichletTree_pathCell_eq ha'] with u hu hh
  intro x
  induction n,hmn using Nat.le_induction with
  | base => simp [inverseBranch]
  | succ k hmk ih =>
    unfold inverseBranch at ih ⊢
    rw [Finset.prod_Ico_succ_top hmk,hh,show pathScale A (k+1) =
        pathScale A k * Fintype.card A from pow_succ _ _]
    have hi : (Fintype.card A:ℝ≥0∞)*ENNReal.ofReal (u (pathNode x k) (x k)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Fintype.card_ne_zero (α := A)))
        (ENNReal.ofReal_pos.mpr (((hu _).2 _).2.mpr (ha _ _))).ne'
    rw [← ih]
    calc
      _ = (pathScale A k * dirichletTree A u (pathCell x k) * inverseBranch u x m k) *
          ((Fintype.card A:ℝ≥0∞)*ENNReal.ofReal (u (pathNode x k) (x k)) *
          ((Fintype.card A:ℝ≥0∞)*ENNReal.ofReal (u (pathNode x k) (x k)))⁻¹) := by
            unfold inverseBranch
            ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hi (by finiteness),mul_one];rfl

omit [Nonempty A] in
theorem inverseBranch_measurable (m n : ℕ) :
    Measurable (fun z : (List A → A → ℝ) × (ℕ → A) => inverseBranch z.1 z.2 m n) := by
  let _ : MeasurableSpace (List A) := ⊤
  let _ : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩
  have hh (i) : Measurable (fun x : ℕ → A => pathNode x i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      exact (measurable_of_countable (fun z : A × List A => z.1 :: z.2)).comp
        ((measurable_pi_apply i).prodMk ih)
  have hv : Measurable (fun z : (List A → A → ℝ) × (List A × A) => z.1 z.2.1 z.2.2) :=
    measurable_from_prod_countable_left fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine Finset.measurable_prod _ fun i _ => ?_
  have hg : Measurable (fun z : (List A → A → ℝ) × (ℕ → A) => z.1 (pathNode z.2 i) (z.2 i)) :=
    hv.comp (measurable_fst.prodMk (((hh i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  exact (measurable_const.mul hg.ennreal_ofReal).inv

theorem tree_reciprocal_le {r : ℕ → ℝ≥0} (hr : ∀ n, 0 < r n)
    {m : ℕ} (hr' : ∀ i ≥ m, 2 ≤ r i) {b : ℝ}
    (hb : ∀ n ≥ m, (∑ i ∈ Finset.Ico m n, 2/(r i:ℝ)) ≤ b)
    {U : List A → Set (A → ℝ)} (hU : ∀ l, MeasurableSet (U l))
    {P : Measure (ℕ → A)} [IsProbabilityMeasure P] (hp : P ≪ uniformPaths A)
    {s : (List A → A → ℝ) → (ℕ → A) → ℝ≥0∞}
    (hs : Measurable (Function.uncurry s)) (ht : ∀ u x, s u x ≠ ∞)
    {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hk : ∀ᵐ u ∂treePrior (fun (l : List A) (_ : A) => r l.length),
      dirichletTree A u ≪ uniformPaths A)
    (hhead : ∀ᵐ u ∂treePrior (fun (l : List A) (_ : A) => r l.length),
      u ∈ Set.pi (shallowNodes A m : Set (List A)) U →
        ∀ x, s u x ≤ C * (pathScale A m * dirichletTree A u (pathCell x m))) :
    let ν := treePrior (fun (l : List A) (_ : A) => r l.length)
    let E := Set.pi (shallowNodes A m : Set (List A)) U
    (∫⁻ u in E, ∫⁻ x, s u x / (dirichletTree A u).rnDeriv (uniformPaths A) x ∂P ∂ν) ≤
      C * ENNReal.ofReal (Real.exp b) * ν E := by
  intro ν E
  have hE : MeasurableSet E := MeasurableSet.pi (Finset.countable_toSet _) (fun l _ => hU l)
  have ha (l : List A) (_ : A) : 0 < r l.length := hr _
  refine reciprocal_path_le hp (ae_restrict_of_ae hk)
    (c := pathScale A) (fun n => (pathScale_mem_Ioo_zero A n).2.ne) uniformPaths_cell_eq_one hs ht
      ?_
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop m] with n hn
  have hm : Measurable (Function.uncurry (fun u x => C * inverseBranch (A := A) u x m n)) :=
    measurable_const.mul (inverseBranch_measurable m n)
  refine le_trans (b := ∫⁻ u in E, ∫⁻ x, C * inverseBranch u x m n ∂P ∂ν)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards
      [ae_restrict_mem hE,ae_restrict_of_ae hhead,
        ae_restrict_of_ae (ae_pathScale_eq_pathScale ha hn),
      ae_restrict_of_ae (dirichletTree_ratio ha)] with u hu hh he hpos
    refine lintegral_mono fun x => ?_
    have hz : pathScale A n * dirichletTree A u (pathCell x n) ≠ 0 :=
      mul_ne_zero (pathScale_mem_Ioo_zero A n).1.ne' (hpos x n).1.ne'
    have hf :=
        ENNReal.mul_ne_top (pathScale_mem_Ioo_zero A n).2.ne
          (measure_ne_top (dirichletTree A u) (pathCell x n))
    change s u x / (pathScale A n * dirichletTree A u (pathCell x n)) ≤ C * inverseBranch u x m n
    apply (ENNReal.div_le_iff hz hf).mpr
    refine (hh hu x).trans_eq ?_
    rw [← he x]
    ac_rfl
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono (g := fun _ => C * ENNReal.ofReal (Real.exp b) * ν E) ?_).trans (by simp)
  intro x
  change (∫⁻ u in E, C * inverseBranch u x m n ∂ν) ≤ C * ENNReal.ofReal (Real.exp b) * ν E
  rw [lintegral_const_mul' _ _ hc]
  apply (mul_le_mul' le_rfl (inverseBranch_mean_le (n := n) hr' hU x)).trans
  rw [mul_assoc C (ENNReal.ofReal _),mul_comm (ENNReal.ofReal _) (ν E)]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb n hn))))

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CellRatio
public import NonparametricBayes.PolyaTree.TreeReciprocal
public import NonparametricBayes.PolyaTree.UnequalSplits

/-! # The mean law of a Dirichlet tree with unequal shapes
GV (2017), Definition 3.20, pp. 48–49 and Theorem 7.1, pp. 165–166, extended to unequal shapes. The prior mean of the random law has the mean splits as its conditional probabilities. Almost every random law dominates the prior mean, for which one reciprocal moment on deep levels is enough.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

theorem splitMean_le {A : Type*} [Fintype A] {a : A → ℝ≥0} (i : A) (hi : 2 ≤ a i) :
    splitMean a i*(∫⁻ p, (ENNReal.ofReal (p i))⁻¹ ∂dirichletLaw a) ≤ ENNReal.ofReal (Real.exp (2/(a i:ℝ))) := by
  classical
  have h1 : 1 ≤ a i := le_trans (by norm_num : (1:ℝ≥0) ≤ 2) hi
  let b : A → ℝ≥0 := Function.update a i (a i-1)
  have hb : b i = a i-1 := Function.update_self _ _ _
  have hp : 0 < b i := by
    rw [hb]
    exact tsub_pos_of_lt (lt_of_lt_of_le (by norm_num) hi)
  have hu : Function.update b i (b i+1) = a := by
    rw [hb,tsub_add_cancel_of_le h1]
    simp [b]
  have h := dirichlet_weighted_eq b i hp (h := fun p => (ENNReal.ofReal (p i))⁻¹) (by fun_prop)
  rw [hu,hb] at h
  have hl : (∫⁻ p, (ENNReal.ofReal (p i))⁻¹*ENNReal.ofReal (p i) ∂dirichletLaw b) ≤ 1 :=
    (lintegral_mono (g := fun _ => 1) fun p => ENNReal.inv_mul_le_one _).trans (by simp)
  have hs : ((∑ j, b j : ℝ≥0):ℝ≥0∞) ≤ ((∑ j, a j : ℝ≥0):ℝ≥0∞) := by
    refine ENNReal.coe_le_coe.mpr (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : j = i
    · rw [hj,hb];exact tsub_le_self
    simp [b,hj]
  have hh := h.symm.le.trans (mul_le_mul' hl hs)
  rw [one_mul] at hh
  have hS : ((∑ j, a j : ℝ≥0):ℝ≥0∞) ≠ 0 := by
    have : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
    exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) hi) this).ne'
  apply (ENNReal.mul_le_mul_iff_left (by exact_mod_cast (hb ▸ hp).ne' : ((a i-1:ℝ≥0):ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top).mp
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hh).trans ?_
  rw [splitMean,ENNReal.div_mul_cancel hS ENNReal.coe_ne_top,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hi' : 2 ≤ (a i:ℝ) := by exact_mod_cast hi
  rw [NNReal.coe_sub h1,NNReal.coe_one]
  have hz : 1 ≤ 2/(a i:ℝ)*(a i-1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (a i:ℝ))]
    linarith
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2/(a i:ℝ))) (by linarith : 0 ≤ (a i:ℝ)-1)]

variable {a : List Bool → Bool → ℝ≥0} {r : ℕ → ℝ≥0} {δ : ℝ≥0}

/-- The prior mean of the random law. -/
def treeBase (a : List Bool → Bool → ℝ≥0) : Measure (ℕ → Bool) := dirichletTree Bool ∘ₘ treePrior a

instance isProbabilityMeasure_treeBase :
    IsProbabilityMeasure (treeBase a) := by unfold treeBase; infer_instance

theorem measurableSet_cell (x : ℕ → Bool) (n : ℕ) : MeasurableSet (pathCell x n) := measurableSet_pathCell _ _

theorem measure_treeBase_pathCell_eq_prod_range (ha : ∀ l, ∃ i, 0 < a l i) (x : ℕ → Bool) (n : ℕ) :
    treeBase a (pathCell x n) = ∏ i ∈ Finset.range n, splitMean (a (pathNode x i)) (x i) := by
  rw [treeBase,Measure.bind_apply (measurableSet_cell x n) (dirichletTree Bool).aemeasurable,
      dirichletTree_mean_eq ha]

theorem toReal_splitMean_eq_shapeMean (a : List Bool → Bool → ℝ≥0) (l : List Bool) :
    (splitMean (a l) false).toReal = shapeMean a l := by
  rw [splitMean,ENNReal.toReal_div,ENNReal.coe_toReal,ENNReal.coe_toReal]
  rfl

theorem binaryFlow_treeBase (h : BalancedShapes a r δ) :
    BinaryFlow (binaryMass (treeBase a)) (shapeMean a) := by
  have ha (l) : ∃ i, 0 < a l i := ⟨false,h.pos l false⟩
  refine ⟨(binaryFlow_binaryMass _).1,fun l => ?_⟩
  obtain ⟨hp,_,h1,h2⟩ := (binaryFlow_binaryMass (treeBase a)).2 l
  have he : binaryMass (treeBase a) (false::l) = binaryMass (treeBase a) l*shapeMean a l := by
    obtain ⟨x,hx⟩ := binaryCell_nonempty (false::l)
    have hxl := hx
    rw [binaryCell_cons] at hxl
    have h0 := binaryCell_eq_pathCell x l.length
    have h3 := binaryCell_eq_pathCell x (l.length+1)
    rw [show pathNode x l.length = l from hxl.1] at h0
    rw [show pathNode x (l.length+1) = false::l from hx] at h3
    unfold binaryMass Measure.real
    rw [h0,h3,measure_treeBase_pathCell_eq_prod_range ha,measure_treeBase_pathCell_eq_prod_range ha,
        Finset.prod_range_succ,ENNReal.toReal_mul,
      show pathNode x l.length = l from hxl.1,show x l.length =
        false from hxl.2,toReal_splitMean_eq_shapeMean]
  have hm := h.mean_mem l
  have hd : (0:ℝ) ≤ δ := δ.coe_nonneg
  refine ⟨hp,⟨hd.trans hm.1,hm.2.trans (by linarith)⟩,he,?_⟩
  linarith

/-- A law is determined by its cell masses. -/
theorem law_eq_of_cells {P Q : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ x n, P (pathCell x n) = Q (pathCell x n)) : P = Q := by
  refine tvDist_eq_zero_iff.mp (le_antisymm (tvDist_le_of_levels fun n => ?_) tvDist_nonneg)
  refine (Finset.sum_eq_zero fun l _ => ?_).le
  obtain ⟨x,hx⟩ := binaryCell_nonempty l
  have he := binaryCell_eq_pathCell x l.length
  rw [show pathNode x l.length = l from hx] at he
  rw [binaryMass,binaryMass,he,measureReal_def,measureReal_def,h,sub_self,abs_zero]

theorem treeBase_eq_uniformPaths {r : ℕ → ℝ≥0} (hr : ∀ i, 0 < r i) :
    treeBase (fun l _ => r l.length) = uniformPaths Bool := by
  refine law_eq_of_cells fun x n => ?_
  have h1 := lintegral_symmetricTreePrior_eq_one hr n x
  rw [lintegral_const_mul' _ _ (pathScale_mem_Ioo_zero Bool n).2.ne] at h1
  have h2 : pathScale Bool n*uniformPaths Bool (pathCell x n) = 1 := uniformPaths_cell_eq_one n x
  rw [treeBase,Measure.bind_apply (measurableSet_cell x n) (dirichletTree Bool).aemeasurable]
  exact (ENNReal.mul_right_inj (pathScale_mem_Ioo_zero Bool n).1.ne'
      (pathScale_mem_Ioo_zero Bool n).2.ne).mp (h1.trans h2.symm)

def tailRatio (a : List Bool → Bool → ℝ≥0) (m n : ℕ) (u : List Bool → Bool → ℝ) (x : ℕ → Bool) :=
  ∏ i ∈ Finset.Ico m n, splitMean (a (pathNode x i)) (x i)*(ENNReal.ofReal (u (pathNode x i) (x i)))⁻¹

theorem tailRatio_measurable (m n : ℕ) : Measurable (Function.uncurry (tailRatio a m n)) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  let _ : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩
  have hh (i) : Measurable (fun x : ℕ → Bool => pathNode x i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      exact (measurable_of_countable (fun z : Bool × List Bool => z.1 :: z.2)).comp
        ((measurable_pi_apply i).prodMk ih)
  have hv : Measurable (fun z : (List Bool → Bool → ℝ) × (List Bool × Bool) =>
      splitMean (a z.2.1) z.2.2*(ENNReal.ofReal (z.1 z.2.1 z.2.2))⁻¹) :=
    measurable_from_prod_countable_left fun p => by
      have h : Measurable (fun u : List Bool → Bool → ℝ => u p.1 p.2) := (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact h.ennreal_ofReal.inv.const_mul (splitMean (a p.1) p.2)
  change Measurable fun z : (List Bool → Bool → ℝ) × (ℕ → Bool) => ∏ i ∈ Finset.Ico m n,
    splitMean (a (pathNode z.2 i)) (z.2 i)*(ENNReal.ofReal (z.1 (pathNode z.2 i) (z.2 i)))⁻¹
  refine Finset.measurable_prod _ fun i _ => ?_
  exact hv.comp (measurable_fst.prodMk
    (((hh i).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem tailRatio_mean_le {m n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ i ≥ m, ∀ l : List Bool, l.length = i → ∀ j, 2 ≤ a l j ∧ 2/(a l j:ℝ) ≤ b i)
    (x : ℕ → Bool) :
    (∫⁻ u, tailRatio a m n u x ∂treePrior a) ≤ ENNReal.ofReal (Real.exp (∑ i ∈ Finset.Ico m n, b i)) := by
  classical
  let g := fun (l : List Bool) (p : Bool → ℝ) => splitMean (a l) (x l.length)*(ENNReal.ofReal (p (x l.length)))⁻¹
  have hg (l) : Measurable (g l) := by unfold g; fun_prop
  have he := lintegral_coordinate_product (fun l : List Bool => dirichletLaw (a l)) ((Finset.Ico m n).image (pathNode x)) hg
  simp_rw [Finset.prod_image (pathNode_injective x).injOn,g,length_pathNode_eq] at he
  refine le_trans (le_of_eq he) ?_
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine Finset.prod_le_prod fun i hi => ?_
  obtain ⟨h1,h2⟩ := hb i (Finset.mem_Ico.mp hi).1 _ (length_pathNode_eq x i) (x i)
  rw [lintegral_const_mul _ (by fun_prop)]
  exact (splitMean_le (a := a (pathNode x i)) (x i) h1).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h2))

theorem ae_cellRatio_eq_cellRatio (ha : ∀ l i, 0 < a l i) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ u ∂treePrior a, ∀ x, cellRatio (treeBase a) (dirichletTree Bool u) n x =
      cellRatio (treeBase a) (dirichletTree Bool u) m x*tailRatio a m n u x := by
  have ha' (l) : ∃ i, 0 < a l i := ⟨false,ha l false⟩
  filter_upwards [ae_onFace_treePrior ha',ae_measure_dirichletTree_pathCell_eq ha'] with u hu hh
  intro x
  induction n,hmn using Nat.le_induction with
  | base => simp [tailRatio]
  | succ k hmk ih =>
    unfold tailRatio at ih ⊢
    have hi : ENNReal.ofReal (u (pathNode x k) (x k)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (((hu _).2 _).2.mpr (ha _ _))).ne'
    rw [Finset.prod_Ico_succ_top hmk,← mul_assoc,← ih,cellRatio,cellRatio,hh,
        measure_treeBase_pathCell_eq_prod_range ha',measure_treeBase_pathCell_eq_prod_range ha',
      Finset.prod_range_succ,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr hi)]
    ring

/-- Almost every random law dominates the prior mean. -/
theorem ae_absolutelyContinuous_treeBase (h : BalancedShapes a r δ) : ∀ᵐ u ∂treePrior a,
    treeBase a ≪ dirichletTree Bool u := by
  have hδ : 0 < (δ:ℝ) := by exact_mod_cast h.share_pos
  have hr' (i) : 0 < δ*r i := mul_pos h.share_pos (h.floor_pos i)
  have hs : Summable (fun i => ((δ*r i : ℝ≥0):ℝ)⁻¹) := by
    refine (h.summable.mul_left (δ:ℝ)⁻¹).congr fun i => ?_
    rw [NNReal.coe_mul,mul_inv]
  obtain ⟨m,hm,hb⟩ := (eventually_reciprocal_tail_le hr' hs zero_lt_one).exists
  have hlow (l : List Bool) (j : Bool) : δ*r l.length ≤ a l j := (mul_le_mul' le_rfl (h.floor l)).trans (h.share l j)
  have hbound : ∀ i ≥ m, ∀ l : List Bool, l.length = i → ∀ j, 2 ≤ a l j ∧ 2/(a l j:ℝ) ≤ 2/((δ*r i : ℝ≥0):ℝ) := by
    rintro i hi l rfl j
    refine ⟨(hm _ hi).trans (hlow l j),div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hr' _) (by exact_mod_cast hlow l j)⟩
  let F := fun n u => ∫⁻ x, tailRatio a m n u x ∂treeBase a
  have hF (n) : Measurable (F n) := (tailRatio_measurable m n).lintegral_prod_right
  have hE : ∀ᶠ n in atTop, (∫⁻ u, F n u ∂treePrior a) ≤ ENNReal.ofReal (Real.exp 1) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    unfold F
    rw [lintegral_lintegral_swap (tailRatio_measurable m n).aemeasurable]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp 1)) fun x => ?_).trans (by simp)
    exact (tailRatio_mean_le hbound x).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb n hn)))
  have hf := ae_lt_top (Measurable.liminf hF) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((lintegral_liminf_le hF).trans (liminf_le_of_frequently_le' hE.frequently)))
  have ht := ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn : m ≤
      n => ae_cellRatio_eq_cellRatio h.pos hn
  filter_upwards [hf,ht,dirichletTree_ratio h.pos] with u h1 h2 h3
  obtain ⟨c,hc,hc'⟩ := exists_le_measure_pathCell (dirichletTree Bool u) m (fun x => (h3 x m).1)
  refine absolutelyContinuous_of_cellRatio ?_
  have hbig : ∀ᶠ n in atTop, (∫⁻ x, cellRatio (treeBase a) (dirichletTree Bool u) n x ∂treeBase a) ≤ c⁻¹*F n u := by
    filter_upwards [eventually_ge_atTop m] with n hn
    unfold F
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc.ne')]
    refine lintegral_mono fun x => ?_
    rw [h2 n hn x]
    refine mul_le_mul' ?_ le_rfl
    rw [cellRatio,div_eq_mul_inv,← one_mul c⁻¹]
    exact mul_le_mul' prob_le_one (ENNReal.inv_le_inv.mpr (hc' x))
  refine ne_top_of_le_ne_top ?_ (liminf_le_liminf hbig)
  rw [ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.mpr hc.ne')]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc.ne') h1.ne

end NonparametricBayes
end

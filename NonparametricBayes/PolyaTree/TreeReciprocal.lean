/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeKL
public import NonparametricBayes.PolyaTree.LogSquareTransfer

/-! # Integrating density and reciprocal under a target law
GV (2017), Theorem 7.1, pp. 165–166. Early levels can have
infinite expected reciprocal. A random lower bound on the
mass of finitely many prefix cells is enough.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Measure (ℕ → A)} [IsProbabilityMeasure P] {r : ℕ → ℝ≥0}

omit [MeasurableSingletonClass A] in
theorem exists_le_measure_pathCell (Q : Measure (ℕ → A)) (n : ℕ)
    (hp : ∀ x, 0 < Q (pathCell x n)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x, c ≤ Q (pathCell x n) := by
  let f := fun l : List A => Q {y | pathNode y n = l}
  have hf : (Set.range (fun x => Q (pathCell x n))).Finite := by
    refine ((List.finite_length_eq A n).image f).subset ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨pathNode x n,length_pathNode_eq x n,congrArg Q ?_⟩
    ext y
    exact (pathCell_iff x y n).symm
  have hn := hf.toFinset_nonempty.mpr (Set.range_nonempty _)
  let c := hf.toFinset.min' hn
  obtain ⟨x,hx⟩ := hf.mem_toFinset.mp (show c ∈ hf.toFinset from Finset.min'_mem _ _)
  exact ⟨c,(hp x).trans_eq hx,fun y => Finset.min'_le _ _ (hf.mem_toFinset.mpr ⟨y,rfl⟩)⟩

theorem lintegral_symmetricTreePrior_eq_one (hr : ∀ i, 0 < r i) (n : ℕ) (x : ℕ → A) :
    (∫⁻ u, pathScale A n * dirichletTree A u (pathCell x n) ∂symmetricTreePrior A r) = 1 := by
  let a := fun (l : List A) (_ : A) => r l.length
  have h (l : List A) (i : A) :
      (Fintype.card A : ℝ≥0∞) * splitMean (a l) i = 1 := by
    have ht : (Fintype.card A:ℝ≥0∞) * r l.length ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
    have hp : (Fintype.card A:ℝ≥0∞) * r l.length ≠ 0 := by have := hr l.length;positivity
    simp only [splitMean,a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ENNReal.coe_mul,ENNReal.coe_natCast,div_eq_mul_inv,← mul_assoc,ENNReal.mul_inv_cancel hp ht]
  have ha (l) : ∃ i, 0 < a l i := ⟨Classical.arbitrary A,hr _⟩
  rw [lintegral_const_mul' _ _ (pathScale_mem_Ioo_zero A n).2.ne,symmetricTreePrior,
      dirichletTree_mean_eq ha]
  have hh := Finset.prod_eq_one (s := Finset.range n) (f := fun j =>
    (Fintype.card A : ℝ≥0∞) * splitMean (a (pathNode x j)) (x j)) (fun _ _ => h _ _)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range] at hh
  exact hh

theorem ae_lintegral_inv_rnDeriv_ne_top (hr : ∀ i, 0 < r i) (hs : Summable (fun i => (r i:ℝ)⁻¹))
    (hp : P ≪ uniformPaths A) :
    ∀ᵐ u ∂symmetricTreePrior A r,
      (∫⁻ x, ((dirichletTree A u).rnDeriv (uniformPaths A) x)⁻¹ ∂P) ≠ ∞ := by
  obtain ⟨m,hm,hb⟩ := (eventually_reciprocal_tail_le hr hs zero_lt_one).exists
  let s := fun (u : List A → A → ℝ) x => pathScale A m * dirichletTree A u (pathCell x m)
  have hsm : Measurable (Function.uncurry s) :=
    measurable_const.mul (measurable_cell_mass (dirichletTree A) m)
  have ht (u x) : s u x ≠ ∞ :=
    ENNReal.mul_ne_top (pathScale_mem_Ioo_zero A m).2.ne (measure_ne_top _ _)
  let K := dirichletTree A
  let L := Kernel.const (List A → A → ℝ) (uniformPaths A)
  let f := fun u x => s u x / (K u).rnDeriv (uniformPaths A) x
  have hg : Measurable (fun u => ∫⁻ x, f u x ∂P) := by
    have he : (fun u => ∫⁻ x, f u x ∂P) =
        fun u => ∫⁻ x, s u x / K.rnDeriv L u x ∂P := by
      funext u
      apply lintegral_congr_ae
      filter_upwards [hp.ae_le (show K.rnDeriv L u =ᵐ[uniformPaths A]
        (K u).rnDeriv (uniformPaths A) from Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := u))]
        with x hx
      simp only [f,hx]
    rw [he]
    exact (hsm.div (K.measurable_rnDeriv L)).lintegral_prod_right
  have hu := tree_reciprocal_le hr hm hb (U := fun _ => univ)
    (fun _ => MeasurableSet.univ) hp hsm ht ENNReal.one_ne_top
      (ae_absolutelyContinuous_symmetricTree A hr hs)
    (ae_of_all _ fun _ _ _ => by simp [s])
  dsimp only at hu
  rw [Set.pi_univ, setLIntegral_univ,measure_univ,one_mul,mul_one] at hu
  have hv := ae_lt_top hg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)
  have ha := dirichletTree_ratio (a := fun (l : List A) (_ : A) => r l.length) (fun _ _ => hr _)
  filter_upwards [hv,ha] with u hu' hu''
  obtain ⟨c,hc,hc'⟩ := exists_le_measure_pathCell (K u) m (fun x => (hu'' x m).1)
  have hd : pathScale A m * c ≠ 0 := mul_ne_zero (pathScale_mem_Ioo_zero A m).1.ne' hc.ne'
  have hd' : pathScale A m * c ≠ ∞ := ENNReal.mul_ne_top (pathScale_mem_Ioo_zero A m).2.ne
    (ne_top_of_le_ne_top (measure_ne_top _ _) (hc' (Classical.arbitrary _)))
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hu'.ne)
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hd)]
  refine lintegral_mono fun x => ?_
  change _ ≤ _ * (s u x / _)
  rw [div_eq_mul_inv,← mul_assoc]
  have hh : 1 ≤ (pathScale A m*c)⁻¹ * s u x :=
    (ENNReal.inv_mul_cancel hd hd').symm.le.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hc' x)))
  exact (one_mul _).symm.le.trans (mul_le_mul' hh le_rfl)

end NonparametricBayes

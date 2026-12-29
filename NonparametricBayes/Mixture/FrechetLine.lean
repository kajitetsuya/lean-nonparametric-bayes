/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LineRemainder
public import NonparametricBayes.Mixture.TaylorGrowth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Exponential Hölder growth of the highest derivative
GV (2017), (9.9), p. 241, and Lemma 9.10, pp. 242–243.
Only increments anchored where the density is positive are
needed. The diagonal derivative bound follows from operator norm.
-/
@[expose] public section
noncomputable section
open Set Real
open scoped ContDiff
namespace NonparametricBayes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p L : X → ℝ}
    {m : ℕ} {γ c : ℝ}

def lineJet (p : X → ℝ) (x z : X) (j : ℕ) (t : ℝ) :=
  iteratedFDeriv ℝ j p (x+t • z) (fun _ => z)

theorem hasDerivAt_lineJet (hp : ContDiff ℝ m p) (x z : X) {j : ℕ} (hj : j < m)
    (t : ℝ) : HasDerivAt (lineJet p x z j) (lineJet p x z (j+1) t) t := by
  have h : DifferentiableAt ℝ (iteratedFDeriv ℝ j p) (x+t • z) :=
    hp.differentiable_iteratedFDeriv (by exact_mod_cast hj) _
  have ht : HasDerivAt (fun y : ℝ => x+y • z) z t := by
    simpa using (((hasDerivAt_id' t).smul_const z).const_add x)
  exact (h.hasFDerivAt.continuousMultilinear_apply_const (fun _ => z)).comp_hasDerivAt t ht

def TopGrowth (p L : X → ℝ) (m : ℕ) (γ c : ℝ) : Prop :=
  ∀ x, 0 < p x → ∀ y, ‖iteratedFDeriv ℝ m p (x+y)-iteratedFDeriv ℝ m p x‖ ≤
    L x*exp (c*‖y‖^2)*‖y‖^γ

theorem TopGrowth.abs_lineJet_le_exp (h : TopGrowth p L m γ c) (hL : ∀ x, 0 ≤ L x)
    (hc : 0 ≤ c) (hg : 0 ≤ γ) {x : X} (hx : 0 < p x) (z : X) (t : ℝ)
    {y : ℝ} (hy : y ∈ uIcc 0 t) :
    |lineJet p x z m y-lineJet p x z m 0| ≤
      L x*exp (c*‖t • z‖^2)*‖t • z‖^γ*‖z‖^m := by
  let F := iteratedFDeriv ℝ m p (x+y • z)-iteratedFDeriv ℝ m p x
  have he : |lineJet p x z m y-lineJet p x z m 0| ≤ ‖F‖*‖z‖^m := by
    simpa only [lineJet,zero_smul,add_zero,F,sub_apply,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs] using
      F.le_opNorm (fun _ => z)
  have ht : ‖y • z‖ ≤ ‖t • z‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa using abs_sub_left_of_mem_uIcc hy) (norm_nonneg _)
  have hm : L x*exp (c*‖y • z‖^2)*‖y • z‖^γ ≤ L x*exp (c*‖t • z‖^2)*‖t • z‖^γ := by
    have := hL x
    gcongr
  exact he.trans (mul_le_mul_of_nonneg_right ((h x hx _).trans hm) (by positivity))

theorem TopGrowth.abs_sub_linePolynomial_le_exp (h : TopGrowth p L m γ c) (hL : ∀ x, 0 ≤ L x)
    (hc : 0 ≤ c) (hg : 0 ≤ γ) (hp : ContDiff ℝ m p) {x : X} (hx : 0 < p x)
    (z : X) (t : ℝ) :
    |p (x+t • z)-linePolynomial m (lineJet p x z) t| ≤
      L x*exp (c*‖t • z‖^2)*‖t • z‖^(m+γ) := by
  have hl := hL x
  have hh := abs_sub_linePolynomial_le_abs_pow m (d := lineJet p x z) (t := t)
    (fun _ hj => hasDerivAt_lineJet hp x z hj) (by positivity)
    (fun _ hy => h.abs_lineJet_le_exp hL hc hg hx z t hy)
  refine hh.trans_eq ?_
  rw [rpow_add_of_nonneg (norm_nonneg _) (Nat.cast_nonneg _) hg,rpow_natCast,
    norm_smul,Real.norm_eq_abs,mul_pow]
  ring

end NonparametricBayes

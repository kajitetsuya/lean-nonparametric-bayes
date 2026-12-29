/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Scalar Pinsker inequality
GV (2017), Lemma B.1(iii), pp. 517–518. The argument gives the
pointwise likelihood inequality including the zero-density boundary.
-/
@[expose] public section
noncomputable section
open InformationTheory Real Set
namespace NonparametricBayes

private def margin (x : ℝ) := klFun x - (3/2)*x + 6 - (27/2)/(x+2)
private def slopeFun (x : ℝ) := log x - 3/2 + (27/2)/(x+2)^2

private theorem margin_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt margin (slopeFun x) x := by
  have hn : x+2 ≠ 0 := by positivity
  have hd := (((hasDerivAt_klFun hx.ne').sub ((hasDerivAt_id' x).const_mul (3/2))).add_const 6).sub
    ((hasDerivAt_const x ((27:ℝ)/2)).div ((hasDerivAt_id' x).add_const 2) hn)
  unfold margin slopeFun
  convert hd using 1
  ring

private theorem slope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slopeFun (x⁻¹ - 27/(x+2)^3) x := by
  have hd := ((Real.hasDerivAt_log hx.ne').sub_const (3/2)).add
    ((hasDerivAt_const x ((27:ℝ)/2)).div (((hasDerivAt_id' x).add_const 2).pow 2)
      (by change (x+2)^2 ≠ 0; positivity))
  unfold slopeFun
  convert hd using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem slope_mono : MonotoneOn slopeFun (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
    (fun x hx => (slope_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (slope_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(slope_deriv hp).deriv, sub_nonneg, ← one_div]
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+8 by linarith)]

private theorem margin_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ margin x := by
  have hs : slopeFun 1 = 0 := by norm_num [slopeFun]
  have hm : margin 1 = 0 := by norm_num [margin,klFun]
  rw [← hm]
  rcases le_total 1 x with h|h
  · have hmono : MonotoneOn margin (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ))
        (fun y hy => (margin_deriv (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
        (fun y hy => (margin_deriv (zero_lt_one.trans_le
          (interior_subset hy))).differentiableAt.differentiableWithinAt)
      intro y hy
      have hl : 1 ≤ y := interior_subset hy
      rw [(margin_deriv (zero_lt_one.trans_le hl)).deriv, ← hs]
      exact slope_mono zero_lt_one (zero_lt_one.trans_le hl) hl
    exact hmono le_rfl h h
  · have hanti : AntitoneOn margin (Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc (0:ℝ) 1)
        (fun y hy => (margin_deriv hy.1).continuousAt.continuousWithinAt)
        (fun y hy => (margin_deriv (interior_subset hy).1).differentiableAt.differentiableWithinAt)
      intro y hy
      have hl : y ∈ Ioc (0:ℝ) 1 := interior_subset hy
      rw [(margin_deriv hl.1).deriv, ← hs]
      exact slope_mono hl.1 zero_lt_one hl.2
    exact hanti ⟨hx,h⟩ ⟨zero_lt_one,le_rfl⟩ h

theorem pinsker_scalar_le {x : ℝ} (hx : 0 ≤ x) :
    (1-x)^2 ≤ ((4+2*x)/3) * klFun x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    norm_num [klFun]
  have hu := margin_nonneg h
  unfold margin at hu
  have hn := (div_le_iff₀ (by positivity : 0 < x+2)).mp (sub_nonneg.mp hu)
  nlinarith

/-- Linear form suitable for integration with either side infinite. -/
theorem two_le_klFun {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    2*t*|1-x| ≤ klFun x + t^2*((4+2*x)/3) := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (4+2*x)/3)).mp
  have h := sq_nonneg (|1-x| - (4+2*x)/3*t)
  rw [sub_sq, sq_abs] at h
  nlinarith [pinsker_scalar_le hx]

end NonparametricBayes

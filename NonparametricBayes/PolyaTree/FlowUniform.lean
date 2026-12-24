/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BinaryFlow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Uniform propagation of split perturbations
Castillo (2017), Theorem 1, p. 2078, and the path-product
step on pp. 2084–2086. The estimate works for arbitrary
binary flows, including zero conditional probabilities.
-/
@[expose] public section
noncomputable section
open Finset Real Set
namespace NonparametricBayes
variable {p q t u : List Bool → ℝ} {C : ℝ} {d e : ℕ → ℝ}

theorem binary_step_bound {x y v w d e C : ℝ} (hx : 0 ≤ x) (hc : x ≤ C)
    (hw : 0 ≤ w) (he : |w-v| ≤ e) (hd : v-1/2 ≤ d) :
    |2*(y*w)-2*(x*v)| ≤ (1+2*(d+e))*|y-x|+2*C*e := by
  have h₀ := (abs_nonneg _).trans he
  have hh : 2*w ≤ 1+2*(d+e) := by linarith [(abs_le.mp he).2]
  rw [show 2*(y*w)-2*(x*v) = (2*w)*(y-x)+(2*x)*(w-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2*w),abs_mul (2*x),abs_of_nonneg (by positivity : 0 ≤ 2*w),
    abs_of_nonneg (by positivity : 0 ≤ 2*x)]
  exact add_le_add (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
    (mul_le_mul (by linarith) he (abs_nonneg _) (by linarith))

theorem BinaryFlow.uniform_step (hp : BinaryFlow p t) (hq : BinaryFlow q u)
    (l : List Bool) (b : Bool) (hc : 2^l.length*p l ≤ C)
    (hd : |t l-1/2| ≤ d l.length) (he : |u l-t l| ≤ e l.length) :
    |2^(l.length+1)*q (b::l)-2^(l.length+1)*p (b::l)| ≤
      (1+2*(d l.length+e l.length))*|2^l.length*q l-2^l.length*p l|+2*C*e l.length := by
  obtain ⟨hn,_,hp₀,hp₁⟩ := hp.2 l
  obtain ⟨_,hw,hq₀,hq₁⟩ := hq.2 l
  have hx : 0 ≤ 2^l.length*p l := by positivity
  have h (v w : ℝ) (hv : v-1/2 ≤ d l.length) (hw' : 0 ≤ w) (he' : |w-v| ≤ e l.length) :
      |2^(l.length+1)*(q l*w)-2^(l.length+1)*(p l*v)| ≤
        (1+2*(d l.length+e l.length))*|2^l.length*q l-2^l.length*p l|+2*C*e l.length := by
    rw [pow_succ',mul_assoc,mul_assoc 2 (2^l.length),← mul_assoc (2^l.length) (q l),
      ← mul_assoc (2^l.length) (p l)]
    exact binary_step_bound hx hc hw' he' hv
  cases b
  · rw [hq₀,hp₀]
    exact h _ _ (abs_le.mp hd).2 hw.1 he
  rw [hq₁,hp₁]
  exact h _ _ (by linarith [(abs_le.mp hd).1]) (sub_nonneg.mpr hw.2)
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm];exact he)

theorem BinaryFlow.uniform_bound (hp : BinaryFlow p t) (hq : BinaryFlow q u)
    (hc : 0 ≤ C) (h : ∀ l : List Bool, 2^l.length*p l ≤ C)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (ht : ∀ l, |t l-1/2| ≤ d l.length) (hu : ∀ l, |u l-t l| ≤ e l.length)
    (l : List Bool) :
    |2^l.length*q l-2^l.length*p l| ≤ 2*C*(∑ i ∈ range l.length, e i)*
      exp (∑ i ∈ range l.length, 2*(d i+e i)) := by
  induction l with
  | nil => simp [hp.1,hq.1]
  | cons b l ih =>
    rw [List.length_cons]
    refine (hp.uniform_step hq l b (h l) (ht l) (hu l)).trans ?_
    let S := ∑ i ∈ range l.length, 2*(d i+e i)
    let T := ∑ i ∈ range l.length, e i
    let r := 2*(d l.length+e l.length)
    have hs : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg zero_le_two (add_nonneg (hd i) (he i))
    have hr : 0 ≤ r := mul_nonneg zero_le_two (add_nonneg (hd _) (he _))
    have hv : 1+r ≤ exp r := by rw [add_comm];exact add_one_le_exp _
    have hw : 2*C*e l.length ≤ 2*C*e l.length*exp (S+r) :=
      le_mul_of_one_le_right (mul_nonneg (by positivity) (he _)) (one_le_exp (add_nonneg hs hr))
    rw [sum_range_succ,sum_range_succ]
    refine (add_le_add (mul_le_mul hv ih (abs_nonneg _) (exp_pos _).le) hw).trans_eq ?_
    change exp r*(2*C*T*exp S)+2*C*e l.length*exp (S+r) =
      2*C*(T+e l.length)*exp (S+r)
    rw [exp_add]
    ring

end NonparametricBayes

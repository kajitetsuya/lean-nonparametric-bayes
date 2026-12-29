/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # First-order expansions about changing centers
Castillo (2017), Theorem 3, pp. 2080–2081. Work with pointwise
expansions on a coupling space. The centering sequence only
has to converge, with no prescribed speed.
-/
@[expose] public section
open Filter Real
open scoped Topology
namespace NonparametricBayes

def RootExpansion (x a : ℕ → ℝ) (p z : ℝ) : Prop :=
  Tendsto a atTop (𝓝 p) ∧ Tendsto (fun n : ℕ => √(n:ℝ)*(x n-a n)) atTop (𝓝 z)


variable {x y a b : ℕ → ℝ} {p q z w : ℝ}

theorem RootExpansion.tendsto_value (h : RootExpansion x a p z) : Tendsto x atTop (𝓝 p) := by
  have ht := h.1.add (h.2.div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ (by positivity : √(n:ℝ) ≠ 0),add_sub_cancel]

theorem RootExpansion.const (p : ℝ) : RootExpansion (fun _ => p) (fun _ => p) p 0 :=
  ⟨tendsto_const_nhds,by simp⟩

theorem RootExpansion.add (h : RootExpansion x a p z) (g : RootExpansion y b q w) :
    RootExpansion (fun n => x n+y n) (fun n => a n+b n) (p+q) (z+w) :=
  ⟨h.1.add g.1,(h.2.add g.2).congr fun n => by ring⟩

theorem RootExpansion.sub (h : RootExpansion x a p z) (g : RootExpansion y b q w) :
    RootExpansion (fun n => x n-y n) (fun n => a n-b n) (p-q) (z-w) :=
  ⟨h.1.sub g.1,(h.2.sub g.2).congr fun n => by ring⟩

theorem RootExpansion.mul (h : RootExpansion x a p z) (g : RootExpansion y b q w) :
    RootExpansion (fun n => x n*y n) (fun n => a n*b n) (p*q) (z*q+p*w) :=
  ⟨h.1.mul g.1,((h.2.mul g.tendsto_value).add (h.1.mul g.2)).congr fun n => by ring⟩

theorem RootExpansion.div (h : RootExpansion x a p z) (g : RootExpansion y b q w) (hq : q ≠ 0) :
    RootExpansion (fun n => x n/y n) (fun n => a n/b n) (p/q) ((z*q-p*w)/(q*q)) := by
  refine ⟨h.1.div g.1 hq,?_⟩
  have ht := ((h.2.mul g.1).sub (h.1.mul g.2)).div (g.tendsto_value.mul g.1) (mul_ne_zero hq hq)
  refine ht.congr' ?_
  filter_upwards [g.tendsto_value.eventually_ne hq,g.1.eventually_ne hq] with n hn hn'
  rw [Pi.div_apply]
  field_simp
  ring

end NonparametricBayes

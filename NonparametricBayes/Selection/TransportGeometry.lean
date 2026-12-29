/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MMLEScales
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # A gap between entropy and movement radii
Rousseau and Szabó, arXiv:1504.04814v3, (C2)–(C3) and
Corollary 2.1, PDF p. 10. Work in one fixed Banach space.
For every token there are two orthogonal directions of norms
2r and 1. The small directions sit strictly between r and 3r.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes.SwitchGrid

abbrev discreteOption (A : Type*) : MeasurableSpace (Option A) := ⊤

attribute [local instance] discreteOption

theorem measurableSingletonClass_option (A : Type*) : MeasurableSingletonClass (Option A) :=
  ⟨fun _ => trivial⟩

attribute [local instance] measurableSingletonClass_option

/-- The space of square-summable sequences indexed by a sign and a natural number. -/
abbrev Space := lp (fun _ : Bool × ℕ => ℝ) 2

def size (r : ℝ) (b : Bool) := if b then 1 else 2*r

def location {k : ℕ} (r : ℝ) (p : Bool × Fin k) : Space :=
  lp.single 2 (p.1,p.2.val) (size r p.1)

variable {k : ℕ} {r : ℝ}

theorem size_pos (hr : 0 < r) (b : Bool) : 0 < size r b := by
  cases b <;> simp [size,hr]

theorem location_norm (hr : 0 < r) (p : Bool × Fin k) :
    ‖location r p‖ = size r p.1 := by
  rw [location,lp.norm_single (by norm_num),Real.norm_eq_abs,abs_of_pos (size_pos hr _)]

theorem le_location (hr : 0 < r) (hu : 3*r < 1) (p : Bool × Fin k) :
    2*r ≤ ‖location r p‖ := by
  rw [location_norm hr,size]
  split <;> linarith

theorem location_sep_le (p q : Bool × Fin k) (h : p ≠ q) :
    ‖location r p‖ ≤ dist (location r p) (location r q) := by
  have he : (p.1,p.2.val) ≠ (q.1,q.2.val) := by
    intro he
    rw [Prod.mk.injEq] at he
    exact h (Prod.ext he.1 (Fin.ext he.2))
  have hh := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (location r p - location r q) (p.1,p.2.val)
  rw [FunLike.coe_sub,Pi.sub_apply,location,location,lp.single_apply_self,
    lp.single_apply_ne _ _ _ he,sub_zero] at hh
  rw [dist_eq_norm,location,lp.norm_single (by norm_num)]
  exact hh

def patch (r : ℝ) (p : Bool × Fin k) := closedBall (location r p) (‖location r p‖/4)

theorem location_mem_patch (r : ℝ) (p : Bool × Fin k) : location r p ∈ patch r p :=
  mem_closedBall_self (by positivity)

theorem patch_unique (hr : 0 < r) {p q : Bool × Fin k} {x : Space}
    (hp : x ∈ patch r p) (hq : x ∈ patch r q) : p = q := by
  by_contra h
  have hd := dist_triangle (location r p) x (location r q)
  rw [dist_comm (location r p) x] at hd
  have hu := location_sep_le (r := r) q p (Ne.symm h)
  rw [dist_comm] at hu
  have hv := (size_pos hr p.1).trans_eq (location_norm hr p).symm
  linarith [location_sep_le (r := r) p q h,mem_closedBall.mp hp,mem_closedBall.mp hq]

theorem lt_norm_of_mem_patch (hr : 0 < r) (hu : 3*r < 1)
    {p : Bool × Fin k} {x : Space} (hx : x ∈ patch r p) : r < ‖x‖ := by
  have hh := norm_sub_norm_le (location r p) x
  rw [← dist_eq_norm,dist_comm] at hh
  linarith [le_location hr hu p,mem_closedBall.mp hx]

open Classical in
def decode (k : ℕ) (r : ℝ) (x : Space) : Option (Bool × Fin k) :=
  if h : ∃ p : Bool × Fin k, x ∈ patch r p then some h.choose else none

theorem decode_eq_some (hr : 0 < r) {p : Bool × Fin k} {x : Space}
    (h : x ∈ patch r p) : decode k r x = some p := by
  have he : ∃ i : Bool × Fin k, x ∈ patch r i := ⟨p,h⟩
  rw [decode,dite_eq_left he]
  exact congrArg some (patch_unique hr he.choose_spec h)

theorem decode_eq_none (k : ℕ) (hr : 0 < r) (hu : 3*r < 1)
    {x : Space} (hx : ‖x‖ ≤ r) : decode k r x = none := by
  rw [decode,dite_eq_right]
  exact fun ⟨_,h⟩ => (lt_norm_of_mem_patch hr hu h).not_ge hx

variable [MeasurableSpace Space] [BorelSpace Space]

theorem decode_measurable (k : ℕ) (hr : 0 < r) : Measurable (decode k r) := by
  refine measurable_to_countable' (fun i => ?_)
  cases i with
  | some p =>
    have he : decode k r ⁻¹' {some p} = patch r p := by
      ext x
      rw [mem_preimage,mem_singleton_iff]
      refine ⟨?_,decode_eq_some hr⟩
      intro h
      unfold decode at h
      split at h
      · rename_i hh
        exact (Option.some.inj h) ▸ hh.choose_spec
      contradiction
    rw [he]
    exact measurableSet_closedBall
  | none =>
    have he : decode k r ⁻¹' {none} = (⋃ p : Bool × Fin k, patch r p)ᶜ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion]
      unfold decode
      split <;> simp_all
    rw [he]
    exact (MeasurableSet.iUnion fun _ => measurableSet_closedBall).compl

end NonparametricBayes.SwitchGrid

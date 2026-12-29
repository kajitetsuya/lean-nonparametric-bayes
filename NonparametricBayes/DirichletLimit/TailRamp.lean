/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.OuterSandwich
public import NonparametricBayes.DirichletLimit.LatticeTest

/-! # Lipschitz tests of a possibly nonmeasurable supremum
GV (2017), Corollary 12.4, p. 365. Ramp each coordinate before taking the
supremum. This makes the test bounded and 1-Lipschitz even
on arrays that are unbounded away from the sampled paths.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open SignWalk

def ramp (a d x : ℝ) := min d (max 0 (x-a))

theorem ramp_mem_Icc_zero {d : ℝ} (hd : 0 ≤ d) (a x : ℝ) :
    ramp a d x ∈ Icc 0 d :=
  ⟨le_min hd (le_max_left _ _),min_le_left _ _⟩

theorem abs_ramp_le_abs_sub (a d x y : ℝ) : |ramp a d x-ramp a d y| ≤ |x-y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_right]

variable {I T : Type*} [Nonempty T] {d : ℝ}

/-- The supremum over thresholds of the ramp of the coordinates of `z`, which is a bounded
Lipschitz test. -/
def rampTest (c : T → I) (two : Bool) (a d : ℝ) (z : I → ℝ) :=
  ⨆ t, ramp a d (statistic two (z (c t)))

def cross (c : T → I) (two : Bool) (a : ℝ) (z : I → ℝ) :=
  ∃ t, a < statistic two (z (c t))

theorem rampTest_mem_Icc_zero (c : T → I) (two : Bool) (a : ℝ) (hd : 0 ≤ d) (z : I → ℝ) :
    rampTest c two a d z ∈ Icc 0 d := by
  have h : BddAbove (range (fun t => ramp a d (statistic two (z (c t))))) :=
    ⟨d,forall_mem_range.mpr fun _ => (ramp_mem_Icc_zero hd _ _).2⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  exact ⟨(ramp_mem_Icc_zero hd _ _).1.trans (le_ciSup h t),
      ciSup_le fun _ => (ramp_mem_Icc_zero hd _ _).2⟩

theorem lipschitzTest_rampTest (c : T → I) (two : Bool) (a : ℝ) (hd : d ∈ Ioc (0:ℝ) 1) :
    LipschitzTest (rampTest c two a d) := by
  constructor
  · intro z
    have he := rampTest_mem_Icc_zero c two a hd.1.le z
    rw [abs_of_nonneg he.1];exact he.2.trans hd.2
  intro x y r _ hx
  have hu (x y : I → ℝ) (h : ∀ i, |x i-y i| ≤ r) :
      rampTest c two a d x ≤ rampTest c two a d y+r := by
    have hb : BddAbove (range (fun t => ramp a d (statistic two (y (c t))))) :=
      ⟨d,forall_mem_range.mpr fun _ => (ramp_mem_Icc_zero hd.1.le _ _).2⟩
    apply ciSup_le
    intro t
    have hs : |statistic two (x (c t))-statistic two (y (c t))| ≤ r := by
      cases two
      · exact h _
      exact (abs_abs_sub_abs_le _ _).trans (h _)
    have h₁ := (abs_le.mp ((abs_ramp_le_abs_sub a d _ _).trans hs)).2
    exact (sub_le_iff_le_add'.mp h₁).trans (add_le_add (le_ciSup hb t) le_rfl)
  exact abs_le.mpr ⟨by linarith [hu y x (fun i => (abs_sub_comm _ _).trans_le (hx i))],
    by linarith [hu x y hx]⟩

omit [Nonempty T] in
theorem le_rampTest {c : T → I} {two : Bool} {a : ℝ} {z : I → ℝ}
    (hd : 0 < d) (h : cross c two (a+d) z) : d ≤ rampTest c two a d z := by
  obtain ⟨t,ht⟩ := h
  have hb : BddAbove (range (fun i => ramp a d (statistic two (z (c i))))) :=
    ⟨d,forall_mem_range.mpr fun _ => (ramp_mem_Icc_zero hd.le _ _).2⟩
  exact le_trans (le_min le_rfl (le_trans (by linarith : d ≤ statistic two (z (c t))-a)
    (le_max_right _ _))) (le_ciSup hb t)

theorem rampTest_nonpos {c : T → I} {two : Bool} {a : ℝ} {z : I → ℝ}
    (_hd : 0 < d) (h : ¬cross c two a z) : rampTest c two a d z ≤ 0 := by
  refine ciSup_le fun t => ?_
  have he : statistic two (z (c t)) ≤ a := le_of_not_gt fun hh => h ⟨t,hh⟩
  exact le_trans (min_le_right _ _) (max_le le_rfl (by linarith))

end NonparametricBayes.BridgeLimit

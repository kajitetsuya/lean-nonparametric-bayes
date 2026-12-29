/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Probability.Notation

/-! # Measurable leftmost maximizers on compact sets
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6. The rule applies to an arbitrary compact search set of real numbers and does not require unique maxima.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology
variable {S : Set ℝ} [CompactSpace S] [Nonempty S]

def peaks (f : C(S,ℝ)) := {x : S | ∀ y, f y ≤ f x}

theorem nonempty_peaks (f : C(S,ℝ)) : (peaks f).Nonempty := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  exact ⟨x,fun y => hx (mem_univ y)⟩

omit [Nonempty S] [CompactSpace S] in
theorem peaks_closed (f : C(S,ℝ)) : IsClosed (peaks f) := by
  simp only [peaks,ofPred_forall]
  exact isClosed_iInter fun y => isClosed_le continuous_const f.continuous

theorem first_exists (f : C(S,ℝ)) : ∃ x : S, IsLeast (peaks f) x :=
  (peaks_closed f).isCompact.exists_isLeast (nonempty_peaks f)

def first (f : C(S,ℝ)) := (first_exists f).choose

theorem isLeast_peaks (f : C(S,ℝ)) : IsLeast (peaks f) (first f) :=
  (first_exists f).choose_spec

theorem first_closed (S : Set ℝ) [CompactSpace S] [Nonempty S] (b : ℝ) :
    IsClosed {f : C(S,ℝ) | (first f:ℝ) ≤ b} := by
  let T := {p : C(S,ℝ) × S | (p.2:ℝ) ≤ b ∧ ∀ y, p.1 y ≤ p.1 p.2}
  have ht : IsClosed T := by
    simp only [T,ofPred_and,ofPred_forall]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    exact isClosed_iInter fun y => isClosed_le (by fun_prop) (by fun_prop)
  have he : {f : C(S,ℝ) | (first f:ℝ) ≤ b} = Prod.fst '' T := by
    ext f
    constructor
    · intro h
      exact ⟨(f,first f),⟨h,(isLeast_peaks f).1⟩,rfl⟩
    rintro ⟨⟨g,x⟩,⟨h₁,h₂⟩,rfl⟩
    exact le_trans (show (first g:ℝ) ≤ x from (isLeast_peaks g).2 h₂) h₁
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ht

theorem first_measurable {Y : Type*} [MeasurableSpace Y] {F : Y → C(S,ℝ)}
    (hf : StronglyMeasurable F) : Measurable (fun y => (first (F y):ℝ)) := by
  borelize C(S,ℝ)
  exact (measurable_of_Iic (f := fun f : C(S,ℝ) => (first f:ℝ))
    fun b => (first_closed S b).measurableSet).comp hf.measurable

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SurvivingBlock

/-! # The fixed infinite gap construction
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The first gap omits its upper endpoint. The second includes both endpoints. The convention at frequency one comes from §2.1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective freq)
open scoped Topology

def separated (ρ T : Seq) :=
  (∀ j, 1 ≤ ρ j) ∧ Monotone ρ ∧ (∀ j, 1 ≤ T j) ∧
    ∀ j, 2*(ρ (j+1))^2*T j ≤ T (j+1)

def hole (ρ T : Seq) (i : ℕ) :=
  ∃ j, freq i ∈ Ico (T j/ρ j) (T j) ∪ Icc (2*T j) (ρ j*T j)

/-- The truth that vanishes at the first coordinate and on the gaps, and elsewhere lies on the
boundary of the hyperrectangle of smoothness `β` and size `M`. -/
def signalTruth (ρ T : Seq) (β M : ℝ) (i : ℕ) :=
  if i = 0 ∨ hole ρ T i then 0 else √(M*(prior β i:ℝ))

variable {ρ T : Seq} {M β : ℝ} {i j l : ℕ}

theorem separated.next (h : separated ρ T) (j : ℕ) :
    2*T j ≤ T (j+1)/ρ (j+1) ∧ ρ j*T j ≤ T (j+1) := by
  have hx := h.1 (j+1)
  have hy := (h.2.1 (Nat.le_succ j)).trans
    (show ρ (j+1) ≤ 2*(ρ (j+1))^2 by nlinarith)
  have ht := zero_le_one.trans (h.2.2.1 j)
  constructor
  · rw [le_div_iff₀ (zero_lt_one.trans_le hx)]
    have hh := mul_le_mul_of_nonneg_right (show ρ (j+1) ≤ (ρ (j+1))^2 by nlinarith) ht
    linarith only [hh,h.2.2.2 j]
  exact (mul_le_mul_of_nonneg_right hy ht).trans (h.2.2.2 j)

theorem separated.mono (h : separated ρ T) : Monotone T := by
  refine monotone_nat_of_le_succ fun j => ?_
  exact (le_mul_of_one_le_left (zero_le_one.trans (h.2.2.1 j)) (h.1 j)).trans (h.next j).2

theorem separated.not_hole_survives (h : separated ρ T) (hi : T j ≤ freq i) (hu : freq i < 2*T j) :
    ¬hole ρ T i := by
  rintro ⟨l,hl⟩
  rcases lt_trichotomy l j with h₁|rfl|h₂
  · have hs := ((h.next l).2.trans (h.mono h₁)).trans hi
    rcases hl with hh|hh
    · exact hh.2.not_ge ((h.mono h₁.le).trans hi)
    rcases hh.2.eq_or_lt with he|he
    · have hx := h.1 (l+1)
      have hy := h.2.1 (Nat.le_succ l)
      have ht := h.2.2.1 l
      have hw : ρ l < 2*(ρ (l+1))^2 := by nlinarith
      exact (mul_lt_mul_of_pos_right hw (zero_lt_one.trans_le ht)).not_ge
        (((h.2.2.2 l).trans (h.mono h₁)).trans (hi.trans he.le))
    exact he.not_ge hs
  · exact hl.elim (fun hh => hh.2.not_ge hi) (fun hh => hu.not_ge hh.1)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have hs := (mul_le_mul_of_nonneg_left (h.mono (show j ≤ s by omega)) zero_le_two).trans
    (h.next s).1
  exact hl.elim (fun hh => hu.not_ge (hs.trans hh.1))
    (fun hh => hu.not_ge ((mul_le_mul_of_nonneg_left (h.mono h₂.le) zero_le_two).trans hh.1))

theorem truth_rectangle (ρ T : Seq) (β : ℝ) (hm : 0 < M) :
    rectangle β M (signalTruth ρ T β M) := by
  intro i
  unfold signalTruth
  split
  · simp only [zero_pow (by decide : 2 ≠ 0)]
    positivity
  exact (sq_sqrt (by positivity)).le

theorem truth_gap (ρ T : Seq) (β M : ℝ) (j : ℕ) :
    gap (signalTruth ρ T β M) (ρ j) (T j) := by
  intro i hi hl
  unfold signalTruth
  apply ite_eq_left
  exact (Or.inr (show hole ρ T i from ⟨j,Or.inl ⟨hi,hl⟩⟩))

theorem truth_core (h : separated ρ T) (hm : 0 < M) (β : ℝ) (hj : 1 < T j) :
    core (signalTruth ρ T β M) M β (T j) := by
  intro i hi hu
  have hn : i ≠ 0 := by
    intro he
    simp [he,freq] at hi
    exact hj.not_ge hi
  rw [signalTruth,ite_eq_right (not_or.mpr ⟨hn,h.not_hole_survives hi hu⟩),sq_sqrt (by positivity)]

end NonparametricBayes.AdaptiveCredibleBall

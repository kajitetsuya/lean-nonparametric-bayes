/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeSeries
public import Mathlib.Data.Nat.Choose.Basic

/-! # A killed-walk recurrence for bridge maxima
GV (2017), Corollary 12.4, p. 365. Count walks ending at zero that
respect an arbitrary set of admissible positions at every step.
Taking every position admissible gives the free kernel.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

abbrev Path (n : ℕ) := Fin n → Bool

def step (b : Bool) : ℤ := if b then 1 else -1

def prefixSum {n : ℕ} (w : Path n) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then step (w i) else 0

def survives (A : Set ℤ) {n : ℕ} (z : ℤ) (w : Path n) : Prop :=
  z + prefixSum w n = 0 ∧ ∀ k ≤ n, z+prefixSum w k ∈ A

def killed (A : Set ℤ) (n : ℕ) (z : ℤ) : ℝ :=
  ∑ w : Path n, if survives A z w then (1:ℝ) else 0

def free := killed univ

variable {A : Set ℤ} {n k : ℕ} {z : ℤ}

theorem initial_eq_zero (w : Path n) : prefixSum w 0 = 0 := by simp [prefixSum]

theorem prefixSum_eq_sum (w : Path n) : prefixSum w n = ∑ i, step (w i) :=
  Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt

theorem prefixSum_eq_step (w : Path n) (b : Bool) (k : ℕ) :
    prefixSum (Fin.cons b w) (k+1) = step b+prefixSum w k := by
  simp [prefixSum,Fin.sum_univ_succ]

theorem survives_cons_iff (w : Path n) (b : Bool) :
    survives A z (Fin.cons b w) ↔ z ∈ A ∧ survives A (z+step b) w := by
  unfold survives
  rw [prefixSum_eq_step,← add_assoc]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨by simpa [initial_eq_zero] using hh 0 (by omega),h,fun i hi => ?_⟩
    simpa only [prefixSum_eq_step,← add_assoc] using hh (i+1) (by omega)
  rintro ⟨hz,h,hh⟩
  refine ⟨h,fun i hi => ?_⟩
  cases i with
  | zero => simpa [initial_eq_zero] using hz
  | succ i => rw [prefixSum_eq_step,← add_assoc];exact hh i (by omega)

theorem killed_eq_zero (hz : z ∉ A) (n : ℕ) : killed A n z = 0 := by
  refine Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hz ?_
  simpa [initial_eq_zero] using h.2 0 (Nat.zero_le _)

theorem killed_zero (hz : z ∈ A) : killed A 0 z = if z = 0 then 1 else 0 := by
  have he (w : Path 0) : survives A z w ↔ z = 0 := by
    simp [survives,prefixSum,hz]
  simp [killed,he]

theorem killed_step_eq (hz : z ∈ A) (n : ℕ) :
    killed A (n+1) z = killed A n (z+1)+killed A n (z-1) := by
  let e : (Bool × Path n) ≃ Path (n+1) := Fin.consEquiv (fun _ => Bool)
  unfold killed
  rw [← e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [show ∀ p, e p = Fin.cons p.1 p.2 from fun _ => rfl,survives_cons_iff,hz,
    true_and,step,ite_true,Bool.false_eq_true,ite_false,sub_eq_add_neg]

theorem free_step_eq (n : ℕ) (z : ℤ) :
    free (n+1) z = free n (z+1)+free n (z-1) :=
  killed_step_eq (mem_univ _) n

theorem free_zero (z : ℤ) : free 0 z = if z = 0 then 1 else 0 :=
  killed_zero (mem_univ _)

end NonparametricBayes.SignWalk

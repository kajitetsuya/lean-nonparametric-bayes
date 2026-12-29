/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BalancedPaths
public import NonparametricBayes.DirichletLimit.WalkReflection

/-! # Finite barrier probability for permuted balanced signs
GV (2017), Corollary 12.4, p. 365. Permuting signs with repeated values is
uniform on paths returning to zero. The multiplicity cancels
between the free and the killed counts.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

variable {n m : ℕ}

def multiplicity (w u : Path n) :=
  ∑ σ : Equiv.Perm (Fin n), if w ∘ σ = u then (1:ℝ) else 0

theorem orbit_count_eq {w u : Path n} (h : prefixSum w n = prefixSum u n) :
    multiplicity w w = multiplicity w u := by
  obtain ⟨σ,rfl⟩ := exists_perm_eq h
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => ?_)
  have he : w ∘ (τ*σ) = w ∘ σ ↔ w ∘ τ = w := by
    constructor
    · intro hu
      funext j
      simpa using congrFun hu (σ.symm j)
    intro hu
    exact congrArg (fun v => v ∘ σ) hu
  simp only [Equiv.coe_mulRight,he]

theorem orbit_positive (w : Path n) : 0 < multiplicity w w := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) =>
    if w ∘ σ = w then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num)
    (Finset.mem_univ (1 : Equiv.Perm (Fin n))))
  simp

theorem sum_eq_multiplicity (A : Set ℤ) {w : Path n} (hw : prefixSum w n = 0) :
    (∑ σ : Equiv.Perm (Fin n), if survives A 0 (w ∘ σ) then (1:ℝ) else 0) =
      multiplicity w w * killed A n 0 := by
  let f (u : Path n) : ℝ := if survives A 0 u then 1 else 0
  let F (σ : Equiv.Perm (Fin n)) u := (if w ∘ σ = u then (1:ℝ) else 0)*f u
  have hh (σ : Equiv.Perm (Fin n)) : f (w ∘ σ) = ∑ u, F σ u := by simp [F,ite_mul]
  change ∑ σ : Equiv.Perm (Fin n), f (w ∘ σ) = _
  simp_rw [hh]
  rw [Finset.sum_comm,killed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : ∑ σ, F σ u = multiplicity w u * f u := (Finset.sum_mul _ _ _).symm
  rw [he]
  change _ = _ * f u
  by_cases ha : survives A 0 u
  · have hu : prefixSum u n = 0 := by simpa using ha.1
    rw [← orbit_count_eq (w := w) (u := u) (hw.trans hu.symm)]
  simp [f,ha]

theorem card_perm_fin_eq_multiplicity {w : Path n} (hw : prefixSum w n = 0) :
    (Fintype.card (Equiv.Perm (Fin n)):ℝ) = multiplicity w w * free n 0 := by
  have h (σ : Equiv.Perm (Fin n)) : survives univ 0 (w ∘ σ) := by
    simp [survives,terminal_perm_eq,hw]
  simpa only [free,h,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    sum_eq_multiplicity univ hw

theorem sum_eq_hitRate (A : Set ℤ) {w : Path (2*m)} (hw : prefixSum w (2*m) = 0) :
    (∑ σ : Equiv.Perm (Fin (2*m)), if ¬survives A 0 (w ∘ σ) then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm (Fin (2*m))) = hitRate A m := by
  have he (p : Prop) [Decidable p] : (if ¬p then (1:ℝ) else 0) = 1-(if p then 1 else 0) := by
    by_cases h : p <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    sum_eq_multiplicity A hw,card_perm_fin_eq_multiplicity hw,sub_div,div_self
      (mul_pos (orbit_positive _) (central_pos _)).ne',
    mul_div_mul_left _ _ (orbit_positive w).ne',hitRate]

end NonparametricBayes.SignWalk

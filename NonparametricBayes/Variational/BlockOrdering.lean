/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.BlockDesign

/-! # A uniform numbering for all zero eigenvalues
Nieman and Szabó, arXiv:2504.03321v1, (11), PDF p. 6.
The active direction of each of the first m+1 blocks comes
first. All other vectors are then enumerated block by block.
The remaining positions in block b have index at least b²+1.
-/
@[expose] public section
noncomputable section
open Set
namespace NonparametricBayes.SpikeSlabGrid

abbrev Mode := Σ b : ℕ, Fin (blockSize b)

def omitted (m b : ℕ) : ℕ := if b ≤ m then 1 else 0

def zeroOffset (m b : ℕ) := m+1 + ∑ i ∈ Finset.range b, (blockSize i-omitted m i)

def modeNumber (m : ℕ) (p : Mode) : ℕ :=
  if p.1 ≤ m ∧ p.2.val = 0 then p.1 else zeroOffset m p.1 + (p.2.val-omitted m p.1)

theorem two_le_blockSize (b : ℕ) : 2*(b+1) ≤ blockSize b := by
  unfold blockSize
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem zeroOffset_succ (m b : ℕ) :
    zeroOffset m (b+1) = zeroOffset m b + (blockSize b - omitted m b) := by
  simp [zeroOffset,Finset.sum_range_succ,add_assoc]

theorem add_le_zeroOffset (m b : ℕ) : m+1+b^2 ≤ zeroOffset m b := by
  induction b with
  | zero => simp [zeroOffset]
  | succ b ih =>
    rw [zeroOffset_succ,show (b+1)^2 = b^2+(2*b+1) by ring]
    have h₁ := two_le_blockSize b
    have h₂ : omitted m b ≤ 1 := by unfold omitted;split <;> omega
    omega

theorem zeroOffset_strictMono (m : ℕ) : StrictMono (zeroOffset m) := by
  apply strictMono_nat_of_lt_succ
  intro b
  rw [zeroOffset_succ]
  have h₁ := two_le_blockSize b
  unfold omitted
  split <;> omega

theorem modeNumber_mem_Ico_zeroOffset (m : ℕ) (p : Mode) (h : ¬ (p.1 ≤ m ∧ p.2.val = 0)) :
    modeNumber m p ∈ Ico (zeroOffset m p.1) (zeroOffset m (p.1+1)) := by
  rw [modeNumber,ite_eq_right h,zeroOffset_succ,mem_Ico]
  have hj := p.2.isLt
  unfold omitted
  split <;> omega

theorem sq_index_le_modeNumber (m : ℕ) (p : Mode) (h : ¬ (p.1 ≤ m ∧ p.2.val = 0)) :
    (p.1+1)^2 ≤ 2*(modeNumber m p+1) := by
  have hh := (add_le_zeroOffset m p.1).trans (modeNumber_mem_Ico_zeroOffset m p h).1
  have hh' : 2*p.1 ≤ p.1^2+1 := by
    cases p.1 <;> nlinarith
  nlinarith

theorem modeNumber_injective (m : ℕ) : Function.Injective (modeNumber m) := by
  have hz (p : Mode) (h : ¬ (p.1 ≤ m ∧ p.2.val = 0)) : m < modeNumber m p := by
    have hh := (add_le_zeroOffset m p.1).trans (modeNumber_mem_Ico_zeroOffset m p h).1
    omega
  intro p q he
  by_cases hp : p.1 ≤ m ∧ p.2.val = 0
  · rw [modeNumber,ite_eq_left hp] at he
    by_cases hq : q.1 ≤ m ∧ q.2.val = 0
    · rw [modeNumber,ite_eq_left hq] at he
      rcases p with ⟨b,i⟩
      rcases q with ⟨c,j⟩
      change b = c at he
      subst c
      exact congrArg (Sigma.mk b) (Fin.ext (hp.2.trans hq.2.symm))
    exact ((hz q hq).not_ge (he ▸ hp.1)).elim
  by_cases hq : q.1 ≤ m ∧ q.2.val = 0
  · have heq : modeNumber m q = q.1 := by rw [modeNumber,ite_eq_left hq]
    rw [heq] at he
    exact ((hz p hp).not_ge (he.symm ▸ hq.1)).elim
  obtain ⟨h₁,h₂⟩ := modeNumber_mem_Ico_zeroOffset m p hp
  obtain ⟨h₃,h₄⟩ := modeNumber_mem_Ico_zeroOffset m q hq
  have hb : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact (h₂.not_ge (((zeroOffset_strictMono m).monotone h).trans (h₃.trans_eq he.symm))).elim
    · exact h
    exact (h₄.not_ge (((zeroOffset_strictMono m).monotone h).trans (h₁.trans_eq he))).elim
  rw [modeNumber,ite_eq_right hp,modeNumber,ite_eq_right hq] at he
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  change b = c at hb
  subst c
  refine congrArg (Sigma.mk b) (Fin.ext ?_)
  simp only [omitted] at he
  simp only at hp hq
  split at he <;> omega

theorem modeNumber_surjective (m : ℕ) : Function.Surjective (modeNumber m) := by
  intro n
  by_cases hn : n ≤ m
  · exact ⟨⟨n,⟨0,blockSize_pos n⟩⟩,by simp [modeNumber,hn]⟩
  have hu : ∃ b, n < zeroOffset m (b+1) := by
    refine ⟨n,lt_of_lt_of_le ?_ (add_le_zeroOffset m _)⟩
    nlinarith
  let b := Nat.find hu
  have hi : n < zeroOffset m (b+1) := Nat.find_spec hu
  have hl : zeroOffset m b ≤ n := by
    by_cases hb : b = 0
    · simp [hb,zeroOffset];omega
    have hh : ¬n < zeroOffset m (b-1+1) := Nat.find_min hu (show b-1 < b by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ b by omega),not_lt] at hh
  rw [zeroOffset_succ] at hi
  let j := n-zeroOffset m b+omitted m b
  have hj : j < blockSize b := by unfold j;omega
  refine ⟨⟨b,⟨j,hj⟩⟩,?_⟩
  have he : ¬(b ≤ m ∧ j = 0) := by
    intro h
    unfold j omitted at h
    split at h <;> omega
  unfold modeNumber
  change (if b ≤ m ∧ j = 0 then b else zeroOffset m b+(j-omitted m b)) = n
  rw [ite_eq_right he]
  unfold j
  omega

def enumerateModes (m : ℕ) : Mode ≃ ℕ :=
  Equiv.ofBijective (modeNumber m) ⟨modeNumber_injective m,modeNumber_surjective m⟩

end NonparametricBayes.SpikeSlabGrid

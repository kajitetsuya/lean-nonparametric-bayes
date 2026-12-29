/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset

/-! # Sums over the ordered partitions of a finite set
A weight is given to every set of indices. The sum over the ordered partitions into s blocks of the products of the weights satisfies a recursion that removes one block. Two bounds follow from the recursion: an upper bound by the powers of a constant, and a comparison of the sums for s and for s+1 blocks.
-/
@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace NonparametricBayes.BlockSums

variable {ι : Type*} [DecidableEq ι]

/-- The sum over the ordered partitions of S into s blocks of the products of the weights. The weight of the empty set is zero in the applications. -/
def blocks (w : Finset ι → ℝ≥0∞) : ℕ → Finset ι → ℝ≥0∞
  | 0, S => if S = ∅ then 1 else 0
  | s+1, S => ∑ B ∈ S.powerset, w B*blocks w s (S \ B)

variable {w : Finset ι → ℝ≥0∞}

theorem blocks_succ (s : ℕ) (S : Finset ι) : blocks w (s+1) S = ∑ B ∈ S.powerset, w B*blocks w s (S \ B) := rfl

theorem blocks_mono {w' : Finset ι → ℝ≥0∞} (s : ℕ) : ∀ S : Finset ι, (∀ B ⊆ S, w B ≤ w' B) → blocks w s S ≤ blocks w' s S := by
  induction s with
  | zero => exact fun S _ => le_rfl
  | succ s ih => exact fun S h => Finset.sum_le_sum fun B hB => mul_le_mul' (h B (mem_powerset.mp hB)) (ih _ fun B' hB' => h B' (hB'.trans sdiff_subset))

/-- An upper bound by the powers of a constant, from a bound for the removal of one block. -/
theorem blocks_le {Φ : Finset ι → ℝ≥0∞} {C : ℝ≥0∞} (h₀ : 1 ≤ Φ ∅) (h : ∀ S : Finset ι, ∑ B ∈ S.powerset, w B*Φ (S \ B) ≤ C*Φ S) (s : ℕ) : ∀ S : Finset ι, blocks w s S ≤ C^s*Φ S := by
  induction s with
  | zero =>
    intro S
    rw [blocks,pow_zero,one_mul]
    split_ifs with hS
    · rwa [hS]
    · exact zero_le
  | succ s ih =>
    intro S
    rw [blocks_succ]
    calc ∑ B ∈ S.powerset, w B*blocks w s (S \ B) ≤ ∑ B ∈ S.powerset, C^s*(w B*Φ (S \ B)) := Finset.sum_le_sum fun B _ => (mul_le_mul' le_rfl (ih _)).trans_eq (by ring)
      _ = C^s*∑ B ∈ S.powerset, w B*Φ (S \ B) := by rw [Finset.mul_sum]
      _ ≤ C^s*(C*Φ S) := mul_le_mul' le_rfl (h S)
      _ = _ := by rw [pow_succ,mul_assoc]

/-- A choice of a set and of an element of it is a choice of an element and of a set without it. -/
theorem sum_element {R : Type*} [AddCommMonoid R] (S : Finset ι) (F : ι → Finset ι → R) : ∑ B ∈ S.powerset, ∑ i ∈ B, F i (B.erase i) = ∑ i ∈ S, ∑ B ∈ (S.erase i).powerset, F i B := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2,p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B,i⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨h.1 h.2,erase_subset_erase i h.1⟩
  · rintro ⟨i,B⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨insert_subset h.1 (h.2.trans (erase_subset _ _)),mem_insert_self _ _⟩
  · rintro ⟨B,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨i,B⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have : i ∉ B := fun hi => notMem_erase i S (h.2 hi)
    simp [erase_insert this]
  · intro p _
    rfl

/-- A choice of a set and of an element outside it is a choice of an element and of a set without it. -/
theorem sum_outside {R : Type*} [AddCommMonoid R] (S : Finset ι) (F : ι → Finset ι → R) : ∑ B ∈ S.powerset, ∑ i ∈ S \ B, F i B = ∑ i ∈ S, ∑ B ∈ (S.erase i).powerset, F i B := by
  refine Finset.sum_comm' fun B i => ?_
  simp only [mem_powerset,mem_sdiff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨subset_erase.mpr ⟨h₁,h₃⟩,h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨(subset_erase.mp h₁).1,h₂,(subset_erase.mp h₁).2⟩

/-- One index can be removed at the cost of a constant, if there are more indices than blocks. -/
theorem blocks_le_sum_blocks {M : ℝ≥0∞} (h₀ : w ∅ = 0)
    (h : ∀ B : Finset ι, 1 < #B → w B ≤ M*∑ i ∈ B, w (B.erase i)) (s : ℕ) : ∀ S : Finset ι, s < #S →
      blocks w s S ≤ s*M*∑ i ∈ S, blocks w s (S.erase i) := by
  induction s with
  | zero =>
    intro S hS
    rw [blocks,ite_eq_right (card_pos.mp hS).ne_empty]
    exact zero_le
  | succ s ih =>
    intro S hS
    have key : ∀ B ∈ S.powerset, w B*blocks w s (S \ B) ≤ M*∑ i ∈ B, w (B.erase i)*blocks w s ((S.erase i) \ (B.erase i))+s*M*∑ i ∈ S \ B, w B*blocks w s ((S.erase i) \ B) := by
      intro B hB
      have hB' := mem_powerset.mp hB
      rcases lt_trichotomy (#B) 1 with h₁ | h₁ | h₁
      · rw [card_eq_zero.mp (Nat.lt_one_iff.mp h₁),h₀,zero_mul]
        exact zero_le
      · refine le_add_left ?_
        have h₂ : s < #(S \ B) := by
          rw [card_sdiff_of_subset hB',h₁]
          lia
        refine (mul_le_mul' le_rfl (ih _ h₂)).trans_eq ?_
        rw [mul_left_comm,Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [erase_sdiff_comm]
      · refine le_add_right ((mul_le_mul' (h B h₁) le_rfl).trans_eq ?_)
        rw [mul_assoc,Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        congr 2
        ext x
        simp only [mem_sdiff,mem_erase,not_and]
        constructor
        · rintro ⟨h₂,h₃⟩
          exact ⟨⟨fun e => h₃ (e ▸ hi),h₂⟩,fun _ => h₃⟩
        · rintro ⟨⟨h₂,h₃⟩,h₄⟩
          exact ⟨h₃,h₄ h₂⟩
    rw [blocks_succ]
    refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_element S (fun i B => w B*blocks w s ((S.erase i) \ B)),sum_outside S (fun i B => w B*blocks w s ((S.erase i) \ B))]
    simp only [blocks_succ]
    push_cast
    ring

/-- The partitions with a block of one element. -/
theorem singleton_le (s : ℕ) (S : Finset ι) : ∑ i ∈ S, w {i}*blocks w s (S.erase i) ≤ blocks w (s+1) S := by
  rw [blocks_succ]
  have e : ∑ i ∈ S, w {i}*blocks w s (S.erase i) = ∑ B ∈ S.map ⟨fun i => ({i} : Finset ι),singleton_injective⟩, w B*blocks w s (S \ B) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [erase_eq]
    rfl
  rw [e]
  refine Finset.sum_le_sum_of_subset fun B hB => ?_
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hB
  exact mem_powerset.mpr (singleton_subset_iff.mpr hi)

/-- One more block costs at most a constant, if every block of one element has at least the weight u. -/
theorem blocks_succ_ge {M u : ℝ≥0∞} (h₀ : w ∅ = 0) (h : ∀ B : Finset ι, 1 < #B → w B ≤ M*∑ i ∈ B, w (B.erase i)) {s : ℕ} {S : Finset ι} (hS : s < #S) (hu : ∀ i ∈ S, u ≤ w {i}) : u*blocks w s S ≤ s*M*blocks w (s+1) S := by
  calc u*blocks w s S ≤ u*(s*M*∑ i ∈ S, blocks w s (S.erase i)) :=
         mul_le_mul' le_rfl (blocks_le_sum_blocks h₀ h s S hS)
    _ = s*M*∑ i ∈ S, u*blocks w s (S.erase i) := by rw [mul_left_comm,Finset.mul_sum]
    _ ≤ s*M*∑ i ∈ S, w {i}*blocks w s (S.erase i) := mul_le_mul' le_rfl (Finset.sum_le_sum fun i hi => mul_le_mul' (hu i hi) le_rfl)
    _ ≤ _ := mul_le_mul' le_rfl (singleton_le s S)

end NonparametricBayes.BlockSums
end

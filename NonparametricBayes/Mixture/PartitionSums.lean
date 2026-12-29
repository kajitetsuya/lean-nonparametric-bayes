/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.BlockSums
public import NonparametricBayes.SpeciesSampling.BlockCounts

/-! # Sums over the partitions with a given number of blocks
The sum over the ordered partitions of a finite set into s blocks is s! times the sum over the partitions with s blocks. Partitions are equivalence relations, as in the results on exchangeable partitions.
-/
@[expose] public section
noncomputable section
open Finset
open scoped ENNReal Nat Classical
namespace NonparametricBayes.PartitionSums
open BlockSums RandomPartition

variable {ι : Type*} [Fintype ι] {w : Finset ι → ℝ≥0∞}

/-- The ordered partitions of S into s blocks. Empty blocks are allowed. -/
def ordered (s : ℕ) (S : Finset ι) : Finset (Fin s → Finset ι) := univ.filter fun A => (∀ k, A k ⊆ S) ∧ ∀ i ∈ S, ∃! k, i ∈ A k

theorem cons_mem_ordered_iff {s : ℕ} {S B : Finset ι} {A : Fin s → Finset ι} :
    (Fin.cons B A : Fin (s+1) → Finset ι) ∈ ordered (s+1) S ↔ B ⊆ S ∧ A ∈ ordered s (S \ B) := by
  simp only [ordered,mem_filter,mem_univ,true_and,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨h₁,fun k i hi => mem_sdiff.mpr ⟨h₂ k hi,fun hB => ?_⟩,fun i hi => ?_⟩
    · obtain ⟨l,-,hl⟩ := h₃ i (h₂ k hi)
      have e₁ := hl 0 (by simpa using hB)
      have e₂ := hl k.succ (by simpa using hi)
      exact (Fin.succ_ne_zero k) (e₂.trans e₁.symm)
    · obtain ⟨hS,hB⟩ := mem_sdiff.mp hi
      obtain ⟨l,h₄,hl⟩ := h₃ i hS
      cases l using Fin.cases with
      | zero => exact absurd (by simpa using h₄) hB
      | succ l => exact ⟨l,by simpa using h₄,fun k hk => Fin.succ_injective _ (hl k.succ (by simpa using hk))⟩
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨⟨h₁,fun k => (h₂ k).trans sdiff_subset⟩,fun i hi => ?_⟩
    by_cases hB : i ∈ B
    · refine ⟨0,by simpa using hB,fun k hk => ?_⟩
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact absurd hB (mem_sdiff.mp (h₂ k (by simpa using hk))).2
    · obtain ⟨l,h₄,hl⟩ := h₃ i (mem_sdiff.mpr ⟨hi,hB⟩)
      refine ⟨l.succ,by simpa using h₄,fun k hk => ?_⟩
      cases k using Fin.cases with
      | zero => exact absurd (by simpa using hk) hB
      | succ k => exact congrArg Fin.succ (hl k (by simpa using hk))

theorem blocks_eq (s : ℕ) : ∀ S : Finset ι, blocks w s S = ∑ A ∈ ordered s S, ∏ k, w (A k) := by
  induction s with
  | zero =>
    intro S
    rw [blocks]
    by_cases hS : S = ∅
    · subst hS
      simp [ordered]
    · obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hS
      have e : ordered 0 S = ∅ := by
        refine filter_eq_empty_iff.mpr fun A _ h => ?_
        obtain ⟨k,-⟩ := h.2 i hi
        exact k.elim0
      rw [e,sum_empty,ite_eq_right hS]
  | succ s ih =>
    intro S
    rw [blocks_succ]
    simp only [ih,mul_sum]
    rw [sum_sigma']
    refine sum_bij' (fun p _ => (Fin.cons p.1 p.2 : Fin (s+1) → Finset ι)) (fun A _ => ⟨A 0,Fin.tail A⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨B,A⟩ h
      simp only [mem_sigma,mem_powerset] at h
      exact cons_mem_ordered_iff.mpr h
    · intro A h
      rw [← Fin.cons_self_tail A,cons_mem_ordered_iff] at h
      simpa only [mem_sigma,mem_powerset] using h
    · rintro ⟨B,A⟩ _
      simp
    · intro A _
      exact Fin.cons_self_tail A
    · rintro ⟨B,A⟩ _
      rw [Fin.prod_univ_succ]
      simp

/-- The sum over all labelings of the indices by s labels. -/
theorem blocks_eq_sum (s : ℕ) : blocks w s univ = ∑ f : ι → Fin s, ∏ k,
    w (univ.filter fun i => f i = k) := by
  rw [blocks_eq]
  refine (sum_bij (fun (f : ι → Fin s) _ => fun k => univ.filter fun i => f i = k) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro f _
    refine mem_filter.mpr ⟨mem_univ _,fun k => subset_univ _,fun i _ => ⟨f i,by simp,fun k hk => ?_⟩⟩
    exact ((mem_filter.mp hk).2).symm
  · intro f _ g _ h
    funext i
    have := congrFun h (f i)
    have hi : i ∈ univ.filter fun j => g j = f i := this ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact (mem_filter.mp hi).2.symm
  · intro A hA
    have h := (mem_filter.mp hA).2.2
    choose f h₁ h₂ using fun i => h i (mem_univ i)
    refine ⟨f,mem_univ _,?_⟩
    funext k
    ext i
    rw [mem_filter]
    exact ⟨fun e => e.2 ▸ h₁ i,fun hi => ⟨mem_univ _,(h₂ i k hi).symm⟩⟩

/-- The block of a class. -/
def block (r : Setoid ι) (q : Quotient r) : Finset ι := univ.filter fun i => Quotient.mk r i = q

/-- The sum over the partitions with s blocks of the products of the weights. -/
def partitionSum (w : Finset ι → ℝ≥0∞) (s : ℕ) : ℝ≥0∞ := ∑ r : Setoid ι, if Fintype.card (Quotient r) = s then ∏ q, w (block r q) else 0

/-- Every partition with s blocks has s! orders of its blocks. -/
theorem partitionSum_eq (h₀ : w ∅ = 0) (s : ℕ) : (s ! : ℝ≥0∞)*partitionSum w s = blocks w s univ := by
  have e₁ (f : ι → Fin s) : ∏ k, w (univ.filter fun i => f i = k) = if Function.Surjective f then ∏ q, w (block (Setoid.ker f) q) else 0 := by
    split_ifs with hf
    · let e := Setoid.quotientKerEquivOfSurjective f hf
      rw [← e.prod_comp]
      refine prod_congr rfl fun q _ => congrArg w ?_
      ext i
      simp only [block,mem_filter,mem_univ,true_and]
      have h₁ : e (Quotient.mk (Setoid.ker f) i) = f i := rfl
      rw [← h₁]
      exact e.injective.eq_iff
    · obtain ⟨k,hk⟩ := not_forall.mp hf
      refine prod_eq_zero (mem_univ k) ?_
      rw [filter_eq_empty_iff.mpr fun i _ hi => hk ⟨i,hi⟩,h₀]
  rw [blocks_eq_sum,partitionSum,mul_sum]
  simp only [e₁]
  rw [← sum_fiberwise univ (fun f : ι → Fin s => Setoid.ker f)]
  refine sum_congr rfl fun r _ => ?_
  have e₂ : ∑ f ∈ univ.filter (fun f : ι → Fin s => Setoid.ker f = r), (if Function.Surjective f then ∏ q, w (block (Setoid.ker f) q) else 0) = ∑ f ∈ univ.filter (fun f : ι → Fin s => Function.Surjective f ∧ Setoid.ker f = r), ∏ q, w (block r q) := by
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun f _ => ?_
    by_cases h₁ : Setoid.ker f = r
    · subst h₁
      by_cases h₂ : Function.Surjective f <;> simp [h₂]
    · simp [h₁]
  have e₃ : #(univ.filter fun f : ι → Fin s => Function.Surjective f ∧ Setoid.ker f = r) = if Fintype.card (Quotient r) = s then s ! else 0 := by
    have := card_surjective_labelings (ι := Fin s) r
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_fin] at this
    convert this
  rw [e₂,sum_const,e₃]
  split_ifs with h
  · rw [nsmul_eq_mul]
  · simp

end NonparametricBayes.PartitionSums
end

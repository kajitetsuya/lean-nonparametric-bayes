/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Order.Setoid.Partition

/-! # Counts of partitions with given block sizes
A partition of a finite set is an equivalence relation, and its type is the multiset of the sizes of its blocks. The number of partitions of a given type is the Bell number of the multiset. The proof counts the labelings of the blocks. Ghosal and van der Vaart (2017), Proposition 14.5, p. 439.
-/
@[expose] public section
noncomputable section
open Finset Nat
open scoped Classical
namespace NonparametricBayes.RandomPartition

variable {α β ι κ : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- Two colorings with the same number of points of each color differ by a bijection. -/
theorem exists_matching_eq {f : α → κ} {g : β → κ}
    (h : ∀ c, Nat.card {a // f a = c} = Nat.card {b // g b = c}) :
    ∃ e : α ≃ β, g ∘ e = f := by
  let k (c : κ) : {a // f a = c} ≃ {b // g b = c} := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h c)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaFiberEquiv g)),?_⟩
  funext a
  exact (k (f a) ⟨a,rfl⟩).2

/-- The number of bijections that match two colorings. -/
theorem card_matchings [DecidableEq κ] {f : α → κ} {g : β → κ} (h : ∀ c, Nat.card {a // f a = c} = Nat.card {b // g b = c}) :
    Nat.card {e : α ≃ β // g ∘ e = f} = ∏ c ∈ univ.image f, (Nat.card {a // f a = c})! := by
  obtain ⟨e,he⟩ := exists_matching_eq h
  have h₁ := DomMulAct.stabilizer_card' f
  simp only [Fintype.card_eq_nat_card] at h₁
  refine Eq.trans ?_ h₁
  refine Nat.card_congr ((Equiv.equivCongr (Equiv.refl α) e.symm).subtypeEquiv fun u => ?_)
  have hu : f ∘ (Equiv.equivCongr (Equiv.refl α) e.symm u) = g ∘ u := by
    funext a
    have := congrFun he (e.symm (u a))
    simpa using this.symm
  rw [hu]

/-- The number of labelings with given numbers of points for the labels. -/
theorem card_labelings {ν : ι → ℕ} (h : ∑ i, ν i = Fintype.card α) :
    Nat.card {f : α → ι // ∀ i, Nat.card {a // f a = i} = ν i}*∏ i, (ν i)! = (Fintype.card α)! := by
  let g : (Σ i, Fin (ν i)) → ι := Sigma.fst
  have hg (i : ι) : Nat.card {b // g b = i} = ν i := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv g |>.symm.trans (Equiv.refl _) |> fun _ => Equiv.sigmaSubtype i),Nat.card_fin]
  have hc : Fintype.card α = Fintype.card (Σ i, Fin (ν i)) := by simp [h]
  have k (f : {f : α → ι // ∀ i, Nat.card {a // f a = i} = ν i}) : Nat.card {e : α ≃ (Σ i, Fin (ν i)) // g ∘ e = f.1} = ∏ i, (ν i)! := by
    refine (card_matchings (fun i => (f.2 i).trans (hg i).symm)).trans ?_
    simp only [f.2]
    refine prod_subset (subset_univ _) fun i _ hi => ?_
    have : ν i = 0 := by
      rw [← f.2 i,Nat.card_eq_zero]
      exact .inl ⟨fun a => hi (mem_image.mpr ⟨a.1,mem_univ _,a.2⟩)⟩
    rw [this,factorial_zero]
  have hs : Fintype.card (α ≃ (Σ i, Fin (ν i))) = (Fintype.card α)! := Fintype.card_equiv (Fintype.equivOfCardEq hc)
  let E : (α ≃ (Σ i, Fin (ν i))) ≃ Σ f : {f : α → ι // ∀ i, Nat.card {a // f a = i} = ν i}, {e : α ≃ (Σ i, Fin (ν i)) // g ∘ e = f.1} :=
    { toFun := fun e => ⟨⟨g ∘ e,fun i => (Nat.card_congr (e.subtypeEquiv fun a => Iff.rfl)).trans (hg i)⟩,⟨e,rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨f,hf⟩,⟨e,he⟩⟩
        change g ∘ e = f at he
        subst he
        rfl }
  rw [← hs,← Nat.card_eq_fintype_card,Nat.card_congr E,Nat.card_sigma]
  simp only [k,sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

/-- The number of points in a block. -/
def blockSize (s : Setoid α) (q : Quotient s) : ℕ := Nat.card {a // Quotient.mk s a = q}

/-- The multiset of the block sizes. -/
def blockType (s : Setoid α) : Multiset ℕ := univ.val.map (blockSize s)

theorem blockSize_pos (s : Setoid α) (q : Quotient s) : 0 < blockSize s q := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  exact Nat.card_pos_iff.mpr ⟨⟨⟨a,rfl⟩⟩,inferInstance⟩

theorem zero_notMem_blockType {s : Setoid α} : 0 ∉ blockType s := fun h => by
  obtain ⟨q,_,hq⟩ := Multiset.mem_map.mp h
  exact (blockSize_pos s q).ne' hq

theorem blockType_sum (s : Setoid α) : (blockType s).sum = Fintype.card α := by
  change ∑ q, blockSize s q = _
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)),Nat.card_sigma]
  rfl

theorem blockType_card (s : Setoid α) : (blockType s).card = Fintype.card (Quotient s) := by
  rw [blockType,Multiset.card_map]
  rfl

theorem count_map_univ [DecidableEq κ] (f : ι → κ) (c : κ) : (univ.val.map f).count c = Nat.card {i // f i = c} := by
  rw [Multiset.count_map,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [eq_comm]
  rfl

/-- The labelings of the blocks of a partition by a set of labels. -/
def labelEquiv (s : Setoid α) : {f : α → ι // Function.Surjective f ∧ Setoid.ker f = s} ≃ (Quotient s ≃ ι) where
  toFun f := (Quotient.congrRight fun a b => iff_of_eq (congrArg (fun r : Setoid α => r a b) f.2.2.symm)).trans (Setoid.quotientKerEquivOfSurjective f.1 f.2.1)
  invFun e := ⟨fun a => e (Quotient.mk s a),e.surjective.comp Quotient.mk_surjective,by
    ext a b
    rw [Setoid.ker_def]
    exact e.injective.eq_iff.trans Quotient.eq⟩
  left_inv f := Subtype.ext rfl
  right_inv e := Equiv.ext fun q => Quotient.inductionOn q fun _ => rfl

omit [Fintype α] [Fintype ι] in
theorem labelEquiv_mk (s : Setoid α) (f : {f : α → ι // Function.Surjective f ∧ Setoid.ker f = s}) (a : α) :
    labelEquiv s f (Quotient.mk s a) = f.1 a := rfl

/-- A partition with `k` blocks has `k!` labelings. -/
theorem card_surjective_labelings (s : Setoid α) :
    Nat.card {f : α → ι // Function.Surjective f ∧ Setoid.ker f = s} = if Fintype.card (Quotient s) = Fintype.card ι then (Fintype.card ι)! else 0 := by
  rw [Nat.card_congr (labelEquiv s),Nat.card_eq_fintype_card]
  split_ifs with h
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq h),h]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (Fintype.card_congr e)⟩

/-- The labelings of a partition with prescribed block sizes. -/
theorem card_sized_labelings (s : Setoid α) {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) :
    Nat.card {f : α → ι // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} =
      if blockType s = univ.val.map ν then ∏ c ∈ univ.image ν, ((univ.val.map ν).count c)! else 0 := by
  let E : {f : α → ι // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} ≃ {e : ι ≃ Quotient s // blockSize s ∘ e = ν} :=
    { toFun := fun f =>
        have h : Function.Surjective f.1 := fun i => by
          obtain ⟨⟨a⟩,_⟩ := Nat.card_pos_iff.mp ((hν i).trans_eq (f.2.1 i).symm)
          exact ⟨a.1,a.2⟩
        ⟨(labelEquiv s ⟨f.1,h,f.2.2⟩).symm,by
          funext i
          rw [← f.2.1 i]
          refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
          rw [Equiv.eq_symm_apply]
          rfl⟩
      invFun := fun e => ⟨((labelEquiv s).symm e.1.symm).1,fun i => by
          rw [← congrFun e.2 i]
          refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
          exact Equiv.symm_apply_eq e.1,((labelEquiv s).symm e.1.symm).2.2⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun e => Subtype.ext (by
        change (labelEquiv s ((labelEquiv s).symm e.1.symm)).symm = e.1
        rw [Equiv.apply_symm_apply,Equiv.symm_symm]) }
  rw [Nat.card_congr E]
  split_ifs with h
  · have h₁ := card_matchings (f := ν) (g := blockSize s) fun c => by
      rw [← count_map_univ,← count_map_univ]
      exact congrArg (Multiset.count c) h.symm
    refine h₁.trans ?_
    simp only [count_map_univ]
  · refine Nat.card_eq_zero.mpr (.inl ⟨fun e => h ?_⟩)
    rw [blockType,← e.2,← Multiset.map_map,← map_univ_equiv e.1]
    rfl

scoped instance finite_partitions : Finite (Setoid α) := Finite.of_injective (fun s : Setoid α => fun a b => s a b) fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)

scoped instance fintype_partitions : Fintype (Setoid α) := Fintype.ofFinite _

/-- The number of partitions with given block sizes. -/
theorem card_blockType {m : Multiset ℕ} (h₀ : 0 ∉ m) (hm : m.sum = Fintype.card α) :
    Nat.card {s : Setoid α // blockType s = m}*((m.map factorial).prod*∏ c ∈ m.toFinset, (m.count c)!) = (Fintype.card α)! := by
  obtain ⟨ν,hν⟩ : ∃ ν : Fin m.card → ℕ, univ.val.map ν = m := by
    refine ⟨fun i => m.toList.get (i.cast (Multiset.length_toList m).symm),?_⟩
    have h := Multiset.coe_toList m
    rw [Fin.univ_val_map]
    conv_rhs => rw [← h]
    congr 1
    refine List.ext_get (by simp) fun i h₁ h₂ => by simp
  have hp (i : Fin m.card) : 0 < ν i := pos_iff_ne_zero.mpr fun h => h₀ (hν ▸ Multiset.mem_map.mpr ⟨i,mem_val.mpr (mem_univ i),h⟩)
  have h₁ := card_labelings (α := α) (ν := ν) ((congrArg Multiset.sum hν).trans hm)
  have h₂ : Nat.card {f : α → Fin m.card // ∀ i, Nat.card {a // f a = i} = ν i} =
      ∑ s : Setoid α, Nat.card {f : α → Fin m.card // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun f => ⟨Setoid.ker f.1,⟨f.1,f.2,rfl⟩⟩
        invFun := fun p => ⟨p.2.1,p.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨s,⟨f,hf,rfl⟩⟩; rfl }
  have h₅ (s : Setoid α) : Nat.card {f : α → Fin m.card // (∀ i, Nat.card {a // f a = i} = ν i) ∧ Setoid.ker f = s} =
      if blockType s = m then ∏ c ∈ univ.image ν, (m.count c)! else 0 := by
    rw [card_sized_labelings s hp,hν]
  rw [sum_congr rfl fun s _ => h₅ s] at h₂
  rw [← sum_filter,sum_const,smul_eq_mul,← Fintype.card_subtype,← Nat.card_eq_fintype_card] at h₂
  have h₃ : univ.image ν = m.toFinset := by
    conv_rhs => rw [← hν]
    rfl
  have h₄ : (m.map factorial).prod = ∏ i, (ν i)! := by
    conv_lhs => rw [← hν]
    rw [Multiset.map_map]
    rfl
  rw [h₂,h₃] at h₁
  rw [h₄,← h₁]
  ring

/-- Mathlib's Bell number of a multiset counts the partitions with these block sizes. -/
theorem card_eq_bell {m : Multiset ℕ} (h₀ : 0 ∉ m) (hm : m.sum = Fintype.card α) :
    Nat.card {s : Setoid α // blockType s = m} = m.bell := by
  have h₁ := card_blockType (α := α) h₀ hm
  have h₂ := Multiset.bell_mul_eq m
  rw [Finset.erase_eq_of_notMem (by simpa using h₀),hm,← h₁,mul_assoc] at h₂
  exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Multiset.prod_pos fun x hx => by
    obtain ⟨c,_,rfl⟩ := Multiset.mem_map.mp hx
    exact factorial_pos _) (prod_pos fun _ _ => factorial_pos _)) h₂).symm

end NonparametricBayes.RandomPartition

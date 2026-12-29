/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.FreeWalk

/-! # Balanced paths are a single permutation orbit
GV (2017), Corollary 12.4, p. 365. Work with permutations of a fixed finite
sign array, as in the without-replacement bootstrap.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

variable {n : ℕ}

def above (w : Path n) := {i | w i = true}

theorem prefixSum_eq (w : Path n) :
    prefixSum w n = 2*(Fintype.card (above w):ℤ)-n := by
  rw [prefixSum_eq_sum]
  have he (i) : step (w i) = (if w i = true then (2:ℤ) else 0)-1 := by
    cases h : w i <;> norm_num [step]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  unfold above
  rw [Fintype.card_subtype]
  simp only [mem_ofPred_eq]
  ring

theorem terminal_perm_eq (w : Path n) (σ : Equiv.Perm (Fin n)) :
    prefixSum (w ∘ σ) n = prefixSum w n := by
  rw [prefixSum_eq_sum,prefixSum_eq_sum]
  exact Equiv.sum_comp σ (fun i => step (w i))

theorem exists_perm_eq {w u : Path n} (h : prefixSum w n = prefixSum u n) :
    ∃ σ : Equiv.Perm (Fin n), w ∘ σ = u := by
  rw [prefixSum_eq,prefixSum_eq] at h
  have hh : Fintype.card (above u) = Fintype.card (above w) := by omega
  have he : Fintype.card ↥((above u)ᶜ) = Fintype.card ↥((above w)ᶜ) := by
    change Fintype.card {i // ¬i ∈ above u} = Fintype.card {i // ¬i ∈ above w}
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    exact congrArg (fun t => Fintype.card (Fin n)-t) hh
  let a := Fintype.equivOfCardEq hh
  let b := Fintype.equivOfCardEq he
  let σ := (Equiv.Set.sumCompl (above u)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.Set.sumCompl (above w)))
  refine ⟨σ,?_⟩
  funext i
  by_cases hi : i ∈ above u
  · have hx : w (a ⟨i,hi⟩).val = true := (a ⟨i,hi⟩).property
    have hy : u i = true := hi
    simpa [σ,Equiv.Set.sumCompl_symm_apply_of_mem hi,hy] using hx
  have hx : w (b ⟨i,hi⟩).val ≠ true := (b ⟨i,hi⟩).property
  have hy : u i ≠ true := hi
  simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_notMem hi,
    ]
  change w (b ⟨i,hi⟩).val = u i
  exact (Bool.eq_false_iff.mpr hx).trans (Bool.eq_false_iff.mpr hy).symm

def initialSigns (m : ℕ) : Path (2*m) := fun i => decide (i.val < m)

theorem initial_balanced_eq_zero (m : ℕ) : prefixSum (initialSigns m) (2*m) = 0 := by
  rw [prefixSum_eq]
  unfold above
  simp only [Fintype.card_subtype,mem_ofPred_eq,initialSigns,decide_eq_true_eq]
  rw [Fin.card_filter_val_lt,min_eq_right (by omega)]
  omega

end NonparametricBayes.SignWalk

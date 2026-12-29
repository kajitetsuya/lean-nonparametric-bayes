/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Canonical labels for unordered partitions
GV (2017), Proposition 4.7, p. 65 and Proposition 5.2, p. 103.
Each class is labeled by its largest index. Inserting a new
smallest label introduces a singleton or joins exactly one class.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace NonparametricBayes
variable {n : ℕ}

def ClassPlan (n : ℕ) := {p : Fin n → Fin n // ∀ i, i ≤ p i ∧ p (p i) = p i}

instance classPlanFinite : Fintype (ClassPlan n) := by unfold ClassPlan;infer_instance

def ClassPlan.root (p : ClassPlan n) (i : Fin n) : Fin n := p.val i

theorem ClassPlan.le_root (p : ClassPlan n) (i : Fin n) : i ≤ p.root i := (p.property i).1

theorem ClassPlan.fixed_eq (p : ClassPlan n) (i : Fin n) : p.root (p.root i) = p.root i :=
  (p.property i).2

theorem ClassPlan.ext {p q : ClassPlan n} (h : ∀ i, p.root i = q.root i) : p = q :=
  Subtype.ext (funext h)

abbrev ClassPlan.Label (p : ClassPlan n) := {j : Fin n // p.root j = j}

def ClassPlan.label (p : ClassPlan n) (i : Fin n) : p.Label := ⟨p.root i,p.fixed_eq i⟩

def ClassPlan.insert (p : ClassPlan n) (k : Option p.Label) : ClassPlan (n+1) := by
  let r : Fin (n+1) → Fin (n+1) := Fin.cons (k.elim 0 fun j => j.val.succ) (fun i => (p.root i).succ)
  refine ⟨r,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨Fin.zero_le _,?_⟩
    cases k with
    | none => simp [r]
    | some j => simp [r,j.property]
  | succ j => simpa [r,p.fixed_eq] using p.le_root j

theorem ClassPlan.root_eq_elim_zero (p : ClassPlan n) (k : Option p.Label) :
    (p.insert k).root 0 = k.elim 0 fun j => j.val.succ := by
  simp [ClassPlan.root,ClassPlan.insert]

theorem ClassPlan.root_eq_succ_root (p : ClassPlan n) (k : Option p.Label) (i : Fin n) :
    (p.insert k).root i.succ = (p.root i).succ := by
  simp [ClassPlan.root,ClassPlan.insert]

theorem ClassPlan.insert_bijective :
    Function.Bijective (fun t : Σ p : ClassPlan n, Option p.Label => t.1.insert t.2) := by
  constructor
  · rintro ⟨p,k⟩ ⟨q,l⟩ he
    change p.insert k = q.insert l at he
    have hp : p = q := by
      apply ClassPlan.ext
      intro i
      exact Fin.succ_injective _ ((p.root_eq_succ_root k i).symm.trans
        ((congrArg (fun s : ClassPlan (n+1) => s.root i.succ) he).trans (q.root_eq_succ_root l i)))
    subst q
    have ht := congrArg (fun s : ClassPlan (n+1) => s.root 0) he
    simp only [root_eq_elim_zero] at ht
    cases k <;> cases l <;> simp_all [Subtype.ext_iff]
    exact Fin.succ_ne_zero _ ht.symm
  · intro s
    have hn (j : Fin n) : s.root j.succ ≠ 0 := (lt_of_lt_of_le (Fin.succ_pos _) (s.le_root _)).ne'
    let p : ClassPlan n := by
      refine ⟨fun j => (s.root j.succ).pred (hn j),?_⟩
      intro i
      refine ⟨Fin.succ_le_succ_iff.mp ?_,Fin.succ_injective _ ?_⟩
      · simpa using s.le_root i.succ
      · simp [s.fixed_eq]
    have he (j : Fin n) : (p.root j).succ = s.root j.succ := by
      change ((s.root j.succ).pred (hn j)).succ = _
      simp
    have hz : ∃ k : Option p.Label, (p.insert k).root 0 = s.root 0 := by
      cases h : s.root 0 using Fin.cases with
      | zero => exact ⟨none,by simp [root_eq_elim_zero]⟩
      | succ j =>
        have hf : p.root j = j := by
          apply Fin.succ_injective
          rw [he,← h,s.fixed_eq]
        exact ⟨some ⟨j,hf⟩,by simp [root_eq_elim_zero]⟩
    obtain ⟨k,hk⟩ := hz
    refine ⟨⟨p,k⟩,ClassPlan.ext ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hk
    | succ j => exact (p.root_eq_succ_root k j).trans (he j)

end NonparametricBayes

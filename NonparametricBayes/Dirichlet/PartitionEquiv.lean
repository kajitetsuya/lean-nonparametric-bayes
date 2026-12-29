/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ClassPlan
public import Mathlib.Order.Setoid.Basic

/-! # Unordered partitions and their canonical labels
GV (2017), Proposition 4.7, p. 65. Partitions are equivalence
relations, so no ordering of blocks contributes multiplicity.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace NonparametricBayes
variable {n : ℕ}

def ClassPlan.relation (p : ClassPlan n) : Setoid (Fin n) := ⟨fun i j => p.root i = p.root j,
  ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩⟩

theorem ClassPlan.relation_injective :
    Function.Injective (ClassPlan.relation (n := n)) := by
  intro p q h
  have he (i j) : p.root i = p.root j ↔ q.root i = q.root j := by
    change p.relation.r i j ↔ q.relation.r i j
    rw [h]
  apply ClassPlan.ext
  intro i
  exact le_antisymm ((q.le_root _).trans_eq ((he _ _).mp (p.fixed_eq i)))
    ((p.le_root _).trans_eq ((he _ _).mpr (q.fixed_eq i)))

theorem ClassPlan.relation_surjective :
    Function.Surjective (ClassPlan.relation (n := n)) := by
  intro s
  let A := fun i => Finset.univ.filter fun j => s.r i j
  have hA (i) : i ∈ A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.refl i⟩
  let r := fun i => (A i).max' ⟨i,hA i⟩
  have hr (i) : s.r i (r i) := (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
  have he (i j) : s.r i j ↔ r i = r j := by
    constructor
    · intro h
      have hs : A i = A j := by
        ext k
        simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun hik => s.trans (s.symm h) hik,fun hjk => s.trans h hjk⟩
      have hi : r i ∈ A i := Finset.max'_mem _ _
      have hj : r j ∈ A j := Finset.max'_mem _ _
      rw [hs] at hi
      rw [← hs] at hj
      exact le_antisymm (Finset.le_max' _ _ hi) (Finset.le_max' _ _ hj)
    · intro h
      exact s.trans (hr i) (h.symm ▸ s.symm (hr j))
  let p : ClassPlan n := ⟨r,fun i => ⟨Finset.le_max' _ _ (hA i),
    ((he _ _).mp (hr i)).symm⟩⟩
  refine ⟨p,Setoid.ext fun i j => ?_⟩
  exact (he i j).symm

def partitionEquiv (n : ℕ) : ClassPlan n ≃ Setoid (Fin n) :=
  Equiv.ofBijective _ ⟨ClassPlan.relation_injective,ClassPlan.relation_surjective⟩

end NonparametricBayes

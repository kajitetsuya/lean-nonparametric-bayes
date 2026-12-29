/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralTail
public import NonparametricBayes.Posterior.IIDUpdate

/-! # Swapping one observation with a fresh independent copy
Rosa, arXiv:2512.20503v1, Theorem 2. Work on the literal augmented product of a
sample with one independent observation. The index can be
chosen deterministically and the observation space is arbitrary.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def replacement (X : Type*) [MeasurableSpace X] {n : ℕ} (i : Fin n) :
    ((Fin n → X) × X) ≃ᵐ ((Fin n → X) × X) :=
  (prependEquiv X n).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => X) (Equiv.swap 0 i.succ)).trans
      (prependEquiv X n).symm)

theorem measurePreserving_replacement (P : Measure X) [IsProbabilityMeasure P] (i : Fin n) :
    MeasurePreserving (replacement X i)
      ((Measure.pi fun _ : Fin n => P).prod P) ((Measure.pi fun _ : Fin n => P).prod P) := by
  have h : MeasurePreserving (prependEquiv X n).symm
      (Measure.pi fun _ : Fin (n+1) => P) ((Measure.pi fun _ : Fin n => P).prod P) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0)
  have he := measurePreserving_piCongrLeft (α := fun _ => X)
    (fun _ : Fin (n+1) => P) (Equiv.swap 0 i.succ)
  exact h.comp (he.comp (MeasurePreserving.symm _ h))

theorem replacement_apply (i : Fin n) (z : (Fin n → X) × X) :
    (replacement X i z).1 i = z.2 ∧ (replacement X i z).2 = z.1 i ∧
      ∀ j ≠ i, (replacement X i z).1 j = z.1 j := by
  let τ := Equiv.swap 0 i.succ
  let w := prependEquiv X n z
  let v := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => X) τ w
  have hv (j : Fin (n+1)) : v (τ j) = w j :=
    MeasurableEquiv.piCongrLeft_apply_apply τ (β := fun _ => X) w j
  have hw : ((fun j : Fin n => w j.succ), w 0) = z := by
    rw [← prependEquiv_symm];exact (prependEquiv X n).symm_apply_apply z
  have h₀ : w 0 = z.2 := congrArg Prod.snd hw
  have h₁ (j : Fin n) : w j.succ = z.1 j := congrFun (congrArg Prod.fst hw) j
  have he : replacement X i z = ((fun j : Fin n => v j.succ),v 0) := prependEquiv_symm v
  rw [he]
  refine ⟨?_,?_,?_⟩
  · simpa [τ] using (hv 0).trans h₀
  · simpa [τ] using (hv i.succ).trans (h₁ i)
  intro j hj
  have hh : τ j.succ = j.succ :=
    Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero (fun h => hj (Fin.succ_injective _ h))
  simpa only [hh] using (hv j.succ).trans (h₁ j)

theorem replacement_sum {E : Type*} [AddCommGroup E]
    (f : X → E) (i : Fin n) (z : (Fin n → X) × X) :
    (∑ j, f (z.1 j)) - (∑ j, f ((replacement X i z).1 j)) = f (z.1 i)-f z.2 := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [(replacement_apply i z).1]
  · intro j _ hj
    rw [(replacement_apply i z).2.2 j hj,sub_self]
  simp

end NonparametricBayes.EmpiricalGram

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Sequential
public import NonparametricBayes.Posterior.FiniteExperiment

/-! # Adding one observation to a finite product
A general reindexing lemma for the proof of GV (2017), Theorem 4.6, p. 62.
The new experiment can differ from the preceding coordinates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NonparametricBayes
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} [IsProbabilityMeasure π]

/-- A singleton-valued experiment leaves the prior unchanged. -/
theorem isPosterior_subsingleton [Subsingleton X] (K : Kernel Θ X) [IsMarkovKernel K] :
    IsPosterior π K (Kernel.const X π) := by
  unfold IsPosterior
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    preimage_swap_prod, Measure.compProd_apply_prod ht hs]
  rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have he : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
  simp [he]

/-- Put the new observation at coordinate zero. -/
def prependEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    ((Fin n → X) × X) ≃ᵐ (Fin (n+1) → X) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm

theorem prependEquiv_symm {n : ℕ} (x : Fin (n+1) → X) :
    (prependEquiv X n).symm x = (fun i : Fin n => x i.succ, x 0) := by
  simp [prependEquiv]
  rfl

theorem finiteExperiment_eq_map_prependEquiv {n : ℕ} (K : Fin (n+1) → Kernel Θ X)
    [∀ i, IsMarkovKernel (K i)] (θ : Θ) :
    finiteExperiment K θ =
      ((finiteExperiment (fun i : Fin n => K i.succ) ×ₖ K 0) θ).map (prependEquiv X n) := by
  symm
  rw [(prependEquiv X n).map_apply_eq_iff_map_symm_apply_eq]
  symm
  rw [Kernel.prod_apply, finiteExperiment_apply, finiteExperiment_apply]
  have he := (measurePreserving_piFinSuccAbove (fun i => K i θ) 0).map_eq
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  change (Measure.pi (fun i => K i θ)).map (Prod.swap ∘ e) = _
  rw [← Measure.map_map measurable_swap e.measurable]
  unfold e
  rw [he, Measure.prod_swap]
  simp

end NonparametricBayes

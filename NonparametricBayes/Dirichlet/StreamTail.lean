/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Independence.InfinitePi

/-! # Removing the first innovation from an iid sequence
Independence and equality in law used in GV (2017), Theorem 4.12, p. 72.
The innovation space and the statistic space are arbitrary measurable spaces.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace NonparametricBayes
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- A statistic computed on the whole remaining sequence has its original
law and is independent of the first innovation. -/
theorem iid_tail_statistic (η : Measure Ω) [IsProbabilityMeasure η]
    {F : (ℕ → Ω) → Y} (hF : Measurable F) :
    (Measure.infinitePi (fun _ : ℕ => η)).map (fun z => (F (fun i => z (i+1)), z 0)) =
      ((Measure.infinitePi (fun _ : ℕ => η)).map F).prod η := by
  let P := Measure.infinitePi (fun _ : ℕ => η)
  let t := fun (z : ℕ → Ω) i => z (i+1)
  have ht : Measurable t := Measurable.of_eval fun i => measurable_pi_apply (i+1)
  have hm : P.map t = P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => η) Nat.succ_injective
  have hi : iIndepFun (fun i (z : ℕ → Ω) => z i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => η) (X := fun _ x => x) (fun _ => measurable_id)
  have hd : Disjoint (Ioi (0 : ℕ)) {0} := disjoint_singleton_right.mpr (by simp)
  have hh := hi.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  let w := fun (z : ↥(Ioi (0 : ℕ)) → Ω) (i : ℕ) => z ⟨i+1, Nat.succ_pos _⟩
  have hw : Measurable w := Measurable.of_eval fun _ => measurable_pi_apply _
  have hu : IndepFun (F ∘ t) (fun z : ℕ → Ω => z 0) P :=
    hh.comp (hF.comp hw) (measurable_pi_apply (⟨0,rfl⟩ : ↥({0} : Set ℕ)))
  have he : P.map (F ∘ t) = P.map F := by rw [← Measure.map_map hF ht, hm]
  refine (hu.map_prod_eq_prod_map_map (hF.comp ht).aemeasurable
    (measurable_pi_apply 0).aemeasurable).trans ?_
  rw [he]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : ℕ => η) 0

end NonparametricBayes

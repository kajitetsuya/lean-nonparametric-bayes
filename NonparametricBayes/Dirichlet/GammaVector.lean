/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaRestore

/-! # Addition of independent gamma vectors
GV (2017), Proposition G.10, p. 567. The individual coordinates and
entire blocks may have zero shape.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NonparametricBayes

/-- Regroup four independent draws by interchanging the middle two. -/
theorem measurePreserving_regroup {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure A) (Q : Measure B) (R : Measure C) (S : Measure D)
    [SFinite P] [SFinite Q] [SFinite R] [SFinite S] :
    MeasurePreserving (fun z : (A × B) × C × D => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((P.prod Q).prod (R.prod S)) ((P.prod R).prod (Q.prod S)) := by
  have h₁ := measurePreserving_prodAssoc P Q (R.prod S)
  have h₂ := (measurePreserving_prodAssoc Q R S).symm _
  have h₃ : MeasurePreserving (Prod.map Prod.swap id)
      ((Q.prod R).prod S) ((R.prod Q).prod S) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id S)
  have h₄ := (measurePreserving_prodAssoc R Q S).comp (h₃.comp h₂)
  have h₅ := ((MeasurePreserving.id P).prod h₄).comp h₁
  exact ((measurePreserving_prodAssoc P R (Q.prod S)).symm _).comp h₅

theorem map_fst_eq_gammaCell (a b : ℝ≥0) :
    ((gammaCell a).prod (gammaCell b)).map (fun z => z.1 + z.2) = gammaCell (a+b) := by
  let s : Fin 2 → ℝ≥0 := ![a,b]
  have he : (Measure.pi fun i => gammaCell (s i)).map
      (MeasurableEquiv.piFinTwo (fun _ => ℝ)) = (gammaCell a).prod (gammaCell b) :=
    (measurePreserving_piFinTwo (α := fun _ => ℝ) (fun i => gammaCell (s i))).map_eq
  rw [← he, Measure.map_map (show Measurable (fun z : ℝ × ℝ => z.1 + z.2) from measurable_fst.add measurable_snd)
    (MeasurableEquiv.piFinTwo _).measurable]
  have h := map_sum_eq_gammaCell s
  simp only [Fin.sum_univ_two] at h
  exact h

variable {I : Type*} [Fintype I]

theorem map_fst_eq_pi_gammaCell (a b : I → ℝ≥0) :
    ((Measure.pi fun i => gammaCell (a i)).prod (Measure.pi fun i => gammaCell (b i))).map
        (fun z => z.1 + z.2) = Measure.pi (fun i => gammaCell (a i+b i)) := by
  let P := fun i => (gammaCell (a i)).prod (gammaCell (b i))
  let f := fun _ : I => fun z : ℝ × ℝ => z.1 + z.2
  have hf (i) : Measurable (f i) := measurable_fst.add measurable_snd
  have he (i) : (P i).map (f i) = gammaCell (a i+b i) := map_fst_eq_gammaCell _ _
  have hi (i) : IsProbabilityMeasure ((P i).map (f i)) := by rw [he]; infer_instance
  have hm := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I
    (fun i => gammaCell (a i)) (fun i => gammaCell (b i))
  rw [← hm.map_eq, Measure.map_map (show Measurable (fun z : (I → ℝ) × (I → ℝ) => z.1 + z.2) from measurable_fst.add measurable_snd) hm.measurable,
    ← show (fun i => (P i).map (f i)) = _ from funext he]
  exact Measure.pi_map_pi (μ := P) (f := f) (fun i => (hf i).aemeasurable)

end NonparametricBayes

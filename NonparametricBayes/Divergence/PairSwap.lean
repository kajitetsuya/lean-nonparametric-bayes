/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Swapping arbitrary subcollections of independent pairs
For GV (2017), Lemma K.4, p. 610. A ghost sample can be swapped with
the original independently in each coordinate. No symmetry of any one
observation law is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {I Y Ω : Type*} [Fintype I] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- Reversing any prescribed pairs in a product leaves the law unchanged. -/
theorem swap_pairs_eq (P : I → Measure Y) [∀ i, IsProbabilityMeasure (P i)] (s : I → Bool) :
    (Measure.pi (fun i => (P i).prod (P i))).map
        (fun z i => if s i then z i else (z i).swap) =
      Measure.pi (fun i => (P i).prod (P i)) := by
  let Q := fun i => (P i).prod (P i)
  let g := fun i (z : Y × Y) => if s i then z else z.swap
  have hm (i) : Measurable (g i) := by
    cases h : s i
    · simpa only [g,h,Bool.false_eq_true,ite_false] using (measurable_swap (α := Y) (β := Y))
    · simp only [g,h,ite_true]
      exact measurable_id
  have he (i) : (Q i).map (g i) = Q i := by
    cases h : s i
    · simpa [g,h,Q] using Measure.prod_swap (μ := P i) (ν := P i)
    · simp [g,h]
  have hi (i) : IsProbabilityMeasure ((Q i).map (g i)) := by rw [he]; infer_instance
  exact (Measure.pi_map_pi (μ := Q) (f := g) (fun i => (hm i).aemeasurable)).trans
    (congrArg Measure.pi (funext he))

/-- The pointwise pairs built from two independent copies have the product
of the coordinate pair laws. -/
theorem iid_pairs_map {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → Y}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) :
    (P.prod P).map (fun z i => (X i z.1, X i z.2)) =
      Measure.pi (fun i => (P.map (X i)).prod (P.map (X i))) := by
  let Q := fun i => P.map (X i)
  have hp (i) : IsProbabilityMeasure (Q i) := by
    unfold Q
    exact ⟨by rw [Measure.map_apply (hm i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let e := MeasurableEquiv.arrowProdEquivProdArrow Y Y I
  have he : ((Measure.pi Q).prod (Measure.pi Q)).map e.symm =
      Measure.pi fun i => (Q i).prod (Q i) :=
    (measurePreserving_arrowProdEquivProdArrow Y Y I Q Q).symm e |>.map_eq
  let F := fun ω i => X i ω
  have hf : Measurable F := Measurable.of_eval hm
  have hq : P.map F = Measure.pi Q := hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)
  rw [← he, ← hq, Measure.map_prod_map _ _ hf hf, Measure.map_map e.symm.measurable (hf.prodMap hf)]
  rfl

end NonparametricBayes

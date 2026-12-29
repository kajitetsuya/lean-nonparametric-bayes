/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CoordinatePosterior

/-! # Product measures characterized by one-coordinate exchanges
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equation (1) and model (7), PDF pp. 4–5. An auxiliary
independent draw from coordinate i may be exchanged with that
coordinate without changing the joint law. This characterizes the
full product, including on uncountable index sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open MeasurableSpace

variable {I E : Type*} [DecidableEq I] [MeasurableSpace E]

def exchange (i : I) (z : (I → E) × E) := (Function.update z.1 i z.2,z.1 i)

theorem exchange_measurable (i : I) : Measurable (exchange (E := E) i) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_)
    ((measurable_pi_apply i).comp measurable_fst)
  by_cases h : j = i
  · subst j;simp only [Function.update_self];exact measurable_snd
  simp only [Function.update_of_ne h]
  exact (measurable_pi_apply j).comp measurable_fst

omit [MeasurableSpace E] in
theorem exchange_involutive (i : I) : Function.Involutive (exchange (E := E) i) := by
  rintro ⟨x,y⟩
  simp [exchange]

omit [MeasurableSpace E] in
theorem preimage_rect (i : I) {B : Finset I} (hi : i ∉ B) (A : I → Set E) (T : Set E) :
    (exchange i) ⁻¹' (Set.pi (↑(insert i B) : Set I) A ×ˢ T) =
      (Set.pi (↑(insert i B) : Set I) (Function.update A i T) ×ˢ A i) := by
  ext ⟨x,y⟩
  simp only [mem_preimage,mem_prod,exchange,Set.mem_pi,Finset.mem_coe,Finset.mem_insert]
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨?_,by simpa using h i (.inl rfl)⟩
    rintro j (rfl|hj)
    · simpa using hx
    have hn : j ≠ i := by rintro rfl;exact hi hj
    simpa [hn] using h j (.inr hj)
  rintro ⟨h,hy⟩
  refine ⟨?_,by simpa using h i (.inl rfl)⟩
  rintro j (rfl|hj)
  · simpa using hy
  have hn : j ≠ i := by rintro rfl;exact hi hj
  simpa [hn] using h j (.inr hj)

theorem measurePreserving_exchange (M : I → Measure E) [∀ i, IsProbabilityMeasure (M i)] (i : I) :
    MeasurePreserving (exchange i) ((Measure.infinitePi M).prod (M i))
      ((Measure.infinitePi M).prod (M i)) := by
  refine ⟨exchange_measurable i,?_⟩
  refine ext_of_generate_finite
    (image2 (· ×ˢ ·) (coordinateBoxes (fun _ : I => E)) {s : Set E | MeasurableSet s})
    (generateFrom_eq_prod generateFrom_coordinateBoxes_eq_pi generateFrom_measurableSet
      isCountablySpanning_coordinateBoxes isCountablySpanning_measurableSet).symm
    (isPiSystem_coordinateBoxes.prod MeasurableSpace.isPiSystem_measurableSet) ?_
    (by simp [Measure.map_apply (exchange_measurable _)])
  rintro _ ⟨_,⟨J,A,hA,ha,rfl⟩,T,hT,rfl⟩
  let B := J.erase i
  have hi : i ∉ B := Finset.notMem_erase _ _
  have he : univ.pi A = Set.pi (↑(insert i B) : Set I) A := by
    refine box_restrict_eq fun j hj => ha j ?_
    exact fun h => hj (by by_cases hji : j=i <;> simp [B,hji,h])
  have hm := (MeasurableSet.pi (Finset.countable_toSet (insert i B)) (fun j _ => hA j)).prod hT
  have hu (j) : MeasurableSet (Function.update A i T j) := by
    by_cases h : j = i
    · subst j;simpa using hT
    simpa [h] using hA j
  rw [he,Measure.map_apply (exchange_measurable _) hm,preimage_rect i hi,
    Measure.prod_prod,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _ => hu j),
    Measure.infinitePi_pi _ (fun j _ => hA j),Finset.prod_insert hi,Finset.prod_insert hi,
    Function.update_self]
  have hp : (∏ j ∈ B, M j (Function.update A i T j)) = ∏ j ∈ B, M j (A j) :=
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := by rintro rfl;exact hi hj
      rw [Function.update_of_ne hji]
  rw [hp]
  ring

end NonparametricBayes.TemperedPosterior

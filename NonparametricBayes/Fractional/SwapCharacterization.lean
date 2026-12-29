/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.SwapProducts
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # One-coordinate exchange and powers of a density
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equations (1) and (7), PDF pp. 4–5. Under an invariant
reference law, invariance of a reweighted law is equivalent to
invariance of its weight almost everywhere.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

variable {I E : Type*} [DecidableEq I] [MeasurableSpace E]

theorem eq_infinitePi_of_exchange (M : I → Measure E) [∀ i, IsProbabilityMeasure (M i)]
    (P : Measure (I → E)) [IsProbabilityMeasure P]
    (h : ∀ i, MeasurePreserving (exchange i) (P.prod (M i)) (P.prod (M i))) :
    P = Measure.infinitePi M := by
  apply Measure.eq_infinitePi
  intro B A hA
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have he : Set.pi (↑(insert i B) : Set I) (Function.update A i univ) =
        Set.pi (B : Set I) A := by
      ext x
      constructor
      · intro hh j hj
        have hji : j ≠ i := by rintro rfl;exact hi hj
        simpa [hji] using hh j (Finset.mem_insert_of_mem hj)
      intro hh j hj
      by_cases hji : j = i
      · simp [hji]
      simpa [hji] using hh j ((Finset.mem_insert.mp hj).resolve_left hji)
    have hm : MeasurableSet (Set.pi (↑(insert i B) : Set I) A ×ˢ (univ : Set E)) :=
      (MeasurableSet.pi (Finset.countable_toSet (insert i B)) (fun j hj => hA j (Finset.mem_coe.mp hj))).prod MeasurableSet.univ
    have hx := (h i).measure_preimage hm.nullMeasurableSet
    rw [preimage_rect i hi,he,Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,
      ih fun j hj => hA j (Finset.mem_insert_of_mem hj)] at hx
    rw [← hx,Finset.prod_insert hi,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Ω → Ω} {w : Ω → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
theorem exchange_weight_eq (hs : Function.Involutive S) (hp : MeasurePreserving S P P)
    (hw : Measurable w) :
    (P.withDensity w).map S = P.withDensity (w ∘ S) := by
  ext A hA
  rw [Measure.map_apply hp.measurable hA,withDensity_apply _ (hp.measurable hA),
    withDensity_apply _ hA,← lintegral_indicator (hp.measurable hA),← lintegral_indicator hA]
  refine Eq.trans (lintegral_congr fun x => ?_) (hp.lintegral_comp
    ((hw.comp hp.measurable).indicator hA))
  by_cases h : S x ∈ A <;> simp [h,hs x]

theorem measurePreserving_withDensity_iff_comp_ae_eq (hs : Function.Involutive S)
    (hp : MeasurePreserving S P P)
    (hw : Measurable w) :
    MeasurePreserving S (P.withDensity w) (P.withDensity w) ↔ w ∘ S =ᵐ[P] w := by
  constructor
  · intro h
    exact (withDensity_eq_iff_of_sigmaFinite (hw.comp hp.measurable).aemeasurable
      hw.aemeasurable).mp ((exchange_weight_eq hs hp hw).symm.trans h.map_eq)
  exact fun h => ⟨hp.measurable,(exchange_weight_eq hs hp hw).trans (withDensity_congr_ae h)⟩

end NonparametricBayes.TemperedPosterior

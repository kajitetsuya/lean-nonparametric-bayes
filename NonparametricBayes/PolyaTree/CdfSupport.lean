/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.IntervalMultiscale
public import NonparametricBayes.PolyaTree.PrimitiveCdf

/-! # Conditional support and the predictive distribution on the interval
Castillo (2017), Theorem 2, p. 2079. Conditional on the data,
almost every draw and the predictive center have densities.
Pushforward to paths commutes with predictive averaging.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval NNReal
namespace NonparametricBayes

/-- A probability measure on the closed unit interval. -/
abbrev IntervalLaw := ProbabilityMeasure I

/-- The map from laws on the unit interval to laws on binary paths given by the dyadic code. -/
def toPaths := lawCode dyadicCode

theorem measurable_toPaths : Measurable toPaths :=
  measurable_lawCode dyadicCode_embedding.measurable

def intervalPredictive (D : Measure IntervalLaw) := sampleOnce I ∘ₘ D

theorem intervalPredictive_probability (D : Measure IntervalLaw) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (intervalPredictive D) := by
  unfold intervalPredictive
  infer_instance

theorem intervalPredictive_map (D : Measure IntervalLaw) :
    (intervalPredictive D).map dyadicCode = sampleOnce (ℕ → Bool) ∘ₘ D.map toPaths := by
  change (D.bind (sampleOnce I)).map dyadicCode = (D.map toPaths).bind (sampleOnce (ℕ → Bool))
  rw [Measure.map_bind (sampleOnce I).aemeasurable dyadicCode_embedding.measurable.aemeasurable,
    Measure.bind_map measurable_toPaths.aemeasurable (sampleOnce _).aemeasurable]
  rfl

theorem intervalPredictive_ac {D : Measure IntervalLaw}
    (h : ∀ᵐ q : IntervalLaw ∂D, (q : Measure I) ≪ volume) : intervalPredictive D ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hv => ?_
  rw [intervalPredictive,Measure.bind_apply hs (sampleOnce I).aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (h.mono fun _ hq => hq hv)

def CdfSupported (n : ℕ) (D : Measure IntervalLaw) :=
  (∀ᵐ q : IntervalLaw ∂D, (q : Measure I) ≪ volume) ∧
    (∀ᵐ q ∂D.map toPaths, WeightedNull primitiveWeight (posteriorField n (D.map toPaths) q))

theorem cdfSupported_of_tree {n : ℕ} {D : Measure IntervalLaw} {a : ℕ → ℝ≥0} {y : TreeData n}
    (he : D.map toPaths = treeLawPosterior a n y)
    (ha : ∀ᵐ u ∂updatedTree (symmetricShapes a) n y,
      dirichletTree Bool u ≪ uniformPaths Bool)
    (hw : ∀ᵐ u ∂updatedTree (symmetricShapes a) n y,
      WeightedNull primitiveWeight (posteriorHaar a y u)) :
    CdfSupported n D := by
  unfold CdfSupported
  rw [he]
  refine ⟨?_,?_⟩
  · have hs : MeasurableSet {q : PathLaw | (q : Measure _) ≪ uniformPaths Bool} :=
      (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
    have hp : ∀ᵐ q : PathLaw ∂D.map toPaths, (q : Measure _) ≪ uniformPaths Bool := by
      rw [he,← (treeLawMap_preserving a y).map_eq]
      exact (ae_map_iff measurable_treeLawMap.aemeasurable hs).mpr ha
    filter_upwards [ae_of_ae_map measurable_toPaths.aemeasurable hp] with q hq
    apply ac_of_generating_map dyadicCode_embedding.measurable dyadicCode_embedding.comap_eq.symm
    rw [dyadic_uniform]
    exact hq
  exact weightedNull_transfer (treeLawMap_preserving a y)
    (measurable_posteriorField n (treeLawPosterior a n y)) (by
      simp_rw [posteriorField_tree]
      exact hw)

theorem cdfSupported_ae {n : ℕ} {P : Measure I} [IsProbabilityMeasure P]
    {a : ℕ → ℝ≥0} {b d c C : ℝ}
    (h : ProcessRegular (P.map dyadicCode) a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    {π : Measure IntervalLaw} [IsProbabilityMeasure π]
    (hπ : π.map toPaths = binaryLawPrior a)
    {R : Kernel (Fin n → I) IntervalLaw} [IsMarkovKernel R]
    (hR : IsPosterior π (sampleIID I n) R) (hn : 0 < n) :
    ∀ᵐ y ∂sampleLaw P n, CdfSupported n (R y) := by
  have := map_dyadic_probability P
  have ha := h.positive_shape hc
  have hs := h.summable hd hc
  have hp := h.ac hb hC
  have he := coded_posterior_eq ha hs dyadicCode_embedding.measurable
    dyadicCode_embedding.comap_eq.symm hπ hp hR
  have hf := (sampleCode_preserving P dyadicCode_embedding.measurable n).quasiMeasurePreserving
  have ht := hf.ae (updatedTree_dominated ha hs hp n)
  have hw := hf.ae (h.support_laws hb hd hc hC primitiveWeight_pos primitiveWeight_admissible hn).1
  filter_upwards [he,ht,hw] with y hy hu hv
  exact cdfSupported_of_tree hy (hu.ae_le (symmetricTree_ac Bool ha hs)) hv

end NonparametricBayes

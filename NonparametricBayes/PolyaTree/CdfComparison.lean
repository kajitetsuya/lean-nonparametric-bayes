/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfSupport

/-! # Conditional integral comparisons for continuous distribution functions
Castillo (2017), Theorem 2, p. 2079. The limiting path here
is the integrated signed Gaussian bridge on dyadic cells.
Its pointwise covariance identification is a separate step.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval NNReal Real Topology
namespace NonparametricBayes

def cdfDraw (n : ℕ) (D : Measure IntervalLaw) (q : IntervalLaw) :=
  cdfFluctuation √(n:ℝ) (q : Measure I) (intervalPredictive D)

def bridgeCdf (P : Measure I) (z : List Bool → Bool → ℝ) :=
  haarPrimitive (bridgeHaar (P.map dyadicCode) z)

def cdfSeparated (P : Measure I) (n : ℕ) (D : Measure IntervalLaw) (ε : ℝ) :=
  ∃ T, ContinuousTest T ∧ ε <
    |(∫ q, T (cdfDraw n D q) ∂D) - ∫ z, T (bridgeCdf P z) ∂normalRows (List Bool)|

attribute [local instance] isProbabilityMeasure_intervalPredictive

variable {D : Measure IntervalLaw} [IsProbabilityMeasure D] {n : ℕ}

omit [IsProbabilityMeasure D] in
theorem posteriorField_eq_haarMass (n : ℕ) (D : Measure IntervalLaw) (q : IntervalLaw) :
    posteriorField n (D.map toPaths) (toPaths q) =
      haarMass (signedCells √(n:ℝ) (q : Measure I) (intervalPredictive D)) := by
  funext l
  rw [signedCells_haar_eq,intervalPredictive_map,posteriorField]
  rfl

theorem CdfSupported.ae_cdfDraw_eq_haarPrimitive (h : CdfSupported n D) :
    ∀ᵐ q ∂D, cdfDraw n D q =
      haarPrimitive (posteriorField n (D.map toPaths) (toPaths q)) := by
  filter_upwards [h.1,ae_of_ae_map measurable_toPaths.aemeasurable h.2] with q hq hw
  rw [posteriorField_eq_haarMass] at hw ⊢
  exact cdfFluctuation_eq_haarPrimitive hw hq (absolutelyContinuous_intervalPredictive h.1)

theorem CdfSupported.integral {T : (I → ℝ) → ℝ}
    (h : CdfSupported n D) (ht : ContinuousTest T) :
    (∫ p, T (haarPrimitive (posteriorField n (D.map toPaths) p)) / primitiveConstant
      ∂D.map toPaths) = (∫ q, T (cdfDraw n D q) ∂D)/primitiveConstant := by
  have hp : IsProbabilityMeasure (D.map toPaths) :=
    ⟨by rw [Measure.map_apply measurable_toPaths .univ,preimage_univ,measure_univ]⟩
  have hi := ht.weightedTest_primitiveWeight.integrable primitiveWeight_pos
    (measurable_posteriorField n (D.map toPaths)) h.2
  rw [integral_map measurable_toPaths.aemeasurable hi.aestronglyMeasurable,← integral_div]
  exact integral_congr_ae (h.ae_cdfDraw_eq_haarPrimitive.mono fun q hq => by dsimp only; rw [hq])

theorem CdfSupported.fieldSeparated_map_dyadicCode {P : Measure I} {ε : ℝ}
    (h : CdfSupported n D) (hs : cdfSeparated P n D ε) :
    fieldSeparated (P.map dyadicCode) primitiveWeight (ε/primitiveConstant) n (D.map toPaths) := by
  obtain ⟨T,ht,he⟩ := hs
  refine ⟨_,ht.weightedTest_primitiveWeight,?_⟩
  rw [h.integral ht,integral_div,← sub_div,abs_div,abs_of_pos primitiveConstant_pos]
  exact div_lt_div_of_pos_right he primitiveConstant_pos

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.HyperDiameter
public import NonparametricBayes.Posterior.Atom

/-! # An actual dominated experiment with a certain observation at the truth
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 1, PDF pp. 11–12. A Bernoulli observation realizes the likelihood ratio on the truth support. Positive evidence at that atom transfers the posterior calculation to all disintegrations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

variable {X : Type*} [MeasurableSpace X]

/-- The kernel that returns `true` with probability `w x` and `false` otherwise. -/
def binary {w : X → ℝ≥0∞} (hw : Measurable w) (_hu : ∀ x, w x ≤ 1) : Kernel X Bool where
  toFun x := w x • Measure.dirac true + (1-w x) • Measure.dirac false
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A _ => ?_
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact (hw.mul measurable_const).add ((measurable_const.sub hw).mul measurable_const)

theorem binary_markov {w : X → ℝ≥0∞} (hw : Measurable w) (hu : ∀ x, w x ≤ 1) :
    IsMarkovKernel (binary hw hu) where
  isProbabilityMeasure x := by
    constructor
    change (w x • Measure.dirac true + (1-w x) • Measure.dirac false) univ = 1
    simp [add_tsub_cancel_of_le (hu x)]
attribute [instance] binary_markov

theorem binary_true {w : X → ℝ≥0∞} (hw : Measurable w) (hu : ∀ x, w x ≤ 1) (x : X) :
    binary hw hu x {true} = w x := by
  change (w x • Measure.dirac true + (1-w x) • Measure.dirac false) {true} = _
  simp

theorem binary_posterior {P : Measure X} [IsProbabilityMeasure P] {Q : Kernel Bool X}
    [IsMarkovKernel Q] {w : X → ℝ≥0∞} {hw : Measurable w} {hu : ∀ x, w x ≤ 1}
    (h : IsPosterior P (binary hw hu) Q)
    (he : (∫⁻ x, w x ∂P) ∈ Ioo (0:ℝ≥0∞) ∞) :
    Q true = weightedUpdate P w P := by
  have hh : (∫⁻ x, binary hw hu x {true} ∂P) ≠ 0 := by
    simp_rw [binary_true]
    exact he.1.ne'
  ext A hA
  rw [h.apply_atom hh hA,weightedUpdate_apply he hA]
  simp_rw [binary_true]

theorem segment_le_one {n : ℝ} (hn : 1 ≤ n) (z : Point) : segmentWeight n z ≤ 1 := by
  unfold segmentWeight
  split
  · exact le_rfl
  exact ordinary_le (zero_le_one.trans hn) _ _

/-- The Bernoulli experiment whose success probability is the segment weight at precision `n`. -/
def binaryRow {n : ℝ} (hn : 1 ≤ n) :=
  binary (segment_measurable n) (segment_le_one hn)

theorem binaryRow_markov {n : ℝ} (hn : 1 ≤ n) : IsMarkovKernel (binaryRow hn) := by
  unfold binaryRow;infer_instance
attribute [instance] binaryRow_markov

theorem origin_certain {n : ℝ} (hn : 1 ≤ n) : binaryRow hn origin = Measure.dirac true := by
  have he : segmentWeight n origin = 1 := by simp [origin,segmentWeight,ordinary]
  change segmentWeight n origin • Measure.dirac true +
    (1-segmentWeight n origin) • Measure.dirac false = _
  rw [he,one_smul,tsub_self,zero_smul,add_zero]

theorem segment_posterior {n : ℝ} {hn : 1 ≤ n} {Q : Kernel Bool Point} [IsMarkovKernel Q]
    (h : IsPosterior productPrior (binaryRow hn) Q) : Q true = hyperPosterior n :=
  binary_posterior h (hyper_valid hn)

end NonparametricBayes.SieveCoverage

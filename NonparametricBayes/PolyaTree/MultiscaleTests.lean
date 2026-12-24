/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RegularConsequences
public import NonparametricBayes.PolyaTree.ConditionalTests

/-! # Conditional multiscale tests from primitive path hypotheses
Castillo (2017), Theorem 3, pp. 2080–2081. This uses the
actual law of the n observations. A single independent source
couples the posterior draw and the limiting bridge.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

theorem measurableSet_weightGap {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (w : I → ℝ) (ε : ℝ) {Y Z : Ω → I → ℝ}
    (hy : ∀ i, Measurable (fun z => Y z i)) (hz : ∀ i, Measurable (fun z => Z z i)) :
    MeasurableSet (weightGap w ε Y Z) := by
  rw [weightGap,ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hy i).sub (hz i)))

def sampleDraw (a : ℕ → ℝ≥0) (n : ℕ) (z : TreeData n × SplitSource) :=
  posteriorHaar a z.1 (coupledSplits z.1 z.2)

def bridgeDraw (P : Measure (ℕ → Bool)) (n : ℕ) (z : TreeData n × SplitSource) :=
  bridgeHaar P (normalArray z.2)

theorem measurable_pair_update {X U V : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace V] {f : X × V → ℝ} {g : X → U → V}
    (hf : Measurable f) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : X × U => f (z.1,g z.1 z.2)) :=
  hf.comp (measurable_fst.prodMk hg)

theorem measurable_sampleDraw (a : ℕ → ℝ≥0) (n : ℕ) (l : List Bool) :
    Measurable (fun z => sampleDraw a n z l) :=
  measurable_pair_update (f := fun w : TreeData n × SplitArray => posteriorHaar a w.1 w.2 l)
    (g := coupledSplits) (measurable_posteriorHaar a n l) (measurable_coupledSplits n)

theorem measurable_bridgeDraw (P : Measure (ℕ → Bool)) (n : ℕ) (l : List Bool) :
    Measurable (fun z => bridgeDraw P n z l) :=
  (measurable_bridgeHaar P l).comp (measurable_normalArray.comp measurable_snd)

attribute [local instance] splitSource_probability treeSource_probability

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C : ℝ} {w : List Bool → ℝ}

theorem ProcessRegular.sample_gap (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => ((sampleLaw P n).prod (splitSourceLaw a))
      (weightGap w ε (sampleDraw a n) (bridgeDraw P n))) atTop (𝓝 0) := by
  refine (h.coupled_uniform hb hd hc hC (h.positive_shape hc) (h.summable hd hc)
    (h.ac hb hC) hw hr he).congr fun n => ?_
  exact ((prefix_preserving P n).prod (MeasurePreserving.id (splitSourceLaw a))).measure_preimage
    (measurableSet_weightGap w ε (measurable_sampleDraw a n)
      (measurable_bridgeDraw P n)).nullMeasurableSet

theorem ProcessRegular.conditional_tests (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => sampleLaw P n
      (testFailure (splitSourceLaw a) w δ (sampleDraw a n) (bridgeDraw P n))) atTop (𝓝 0) :=
  testFailure_tendsto (D := TreeData) (sampleLaw P) (splitSourceLaw a) w
    (sampleDraw a) (bridgeDraw P) (fun _ => h.sample_gap hb hd hc hC hw hr) hδ

end NonparametricBayes

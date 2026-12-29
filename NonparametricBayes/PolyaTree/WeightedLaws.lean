/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightedTests
public import NonparametricBayes.PolyaTree.ConditionalTests
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Law comparisons via a common randomization
Castillo (2017), Theorem 3, pp. 2080–2081, and (27), p. 2100.
The event is expressed by existence of one separating test.
Neither optimization nor a measurable selector is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NonparametricBayes

variable {U V W I : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {ν : Measure U} {Q : Measure V} {R : Measure W} {w : I → ℝ} {F : (I → ℝ) → ℝ}

/-- Some bounded test that is Lipschitz for the `w`-weighted norm has means under the two laws
that differ by more than `δ`. -/
def WeightedSeparated (w : I → ℝ) (δ : ℝ) (Q : Measure V) (Y : V → I → ℝ)
    (R : Measure W) (Z : W → I → ℝ) :=
  ∃ F, WeightedTest w F ∧ δ < |(∫ v, F (Y v) ∂Q) - ∫ z, F (Z z) ∂R|

variable [Countable I]

theorem measurableSet_weightedNull (w : I → ℝ) {Y : V → I → ℝ}
    (hm : ∀ i, Measurable (fun v => Y v i)) :
    MeasurableSet {v | WeightedNull w (Y v)} := by
  have hi : (cofinite : Filter I).IsCountablyGenerated :=
    HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, by
      simpa only [subset_univ,and_true] using countable_ofPred_finite_subset
        (countable_univ : (univ : Set I).Countable)⟩
  exact measurableSet_tendsto_fun (l := cofinite) (f := fun i v => Y v i / w i)
    (g := fun _ => (0:ℝ)) (fun i => (hm i).div_const (w i)) measurable_const

theorem weightedNull_transfer {f : U → V} (hf : MeasurePreserving f ν Q)
    {Y : V → I → ℝ} (hm : ∀ i, Measurable (fun v => Y v i))
    (hy : ∀ᵐ u ∂ν, WeightedNull w (Y (f u))) : ∀ᵐ v ∂Q, WeightedNull w (Y v) := by
  rw [← hf.map_eq]
  exact (ae_map_iff hf.measurable.aemeasurable (measurableSet_weightedNull w hm)).mpr hy

theorem WeightedTest.integral_transfer [IsFiniteMeasure Q]
    (hF : WeightedTest w F) (hw : ∀ i, 0 < w i)
    {f : U → V} (hf : MeasurePreserving f ν Q)
    {Y : V → I → ℝ} (hm : ∀ i, Measurable (fun v => Y v i))
    (hy : ∀ᵐ u ∂ν, WeightedNull w (Y (f u))) :
    (∫ v, F (Y v) ∂Q) = ∫ u, F (Y (f u)) ∂ν := by
  have hi := hF.integrable hw hm (weightedNull_transfer hf hm hy)
  rw [← hf.map_eq] at hi ⊢
  exact integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable

theorem WeightedSeparated.exists_pair [IsFiniteMeasure ν] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    {Y : V → I → ℝ} {Z : W → I → ℝ} {δ : ℝ}
    (h : WeightedSeparated w δ Q Y R Z) (hw : ∀ i, 0 < w i)
    {f : U → V} {g : U → W} (hf : MeasurePreserving f ν Q) (hg : MeasurePreserving g ν R)
    (hm : ∀ i, Measurable (fun v => Y v i)) (hn : ∀ i, Measurable (fun z => Z z i))
    (hy : ∀ᵐ u ∂ν, WeightedNull w (Y (f u))) (hz : ∀ᵐ u ∂ν, WeightedNull w (Z (g u))) :
    ∃ A B, CoupledTests ν w (Y ∘ f) (Z ∘ g) A B ∧
      δ < |(∫ u, A u ∂ν) - ∫ u, B u ∂ν| := by
  obtain ⟨T,hT,hs⟩ := h
  rw [hT.integral_transfer hw hf hm hy,hT.integral_transfer hw hg hn hz] at hs
  refine ⟨fun u => T (Y (f u)),fun u => T (Z (g u)),?_,hs⟩
  refine ⟨hT.integrable hw (Y := Y ∘ f) (fun i => (hm i).comp hf.measurable) hy,
    hT.integrable hw (Y := Z ∘ g) (fun i => (hn i).comp hg.measurable) hz,?_,?_⟩
  · filter_upwards [hy,hz] with u hu hv
    exact (abs_sub _ _).trans ((add_le_add (hT.1 _ hu) (hT.1 _ hv)).trans (by norm_num))
  intro ε he
  filter_upwards [hy,hz] with u hu hv
  exact hT.2 _ _ hu hv ε he

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MultiscaleTests
public import NonparametricBayes.PolyaTree.WeightedLaws

/-! # Support of both laws on the weighted null space
Castillo (2017), Theorem 3, pp. 2080–2081. Transfer from
the common source to the canonical conditional laws only
requires countably many measurable coordinates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_normalPair isProbabilityMeasure_splitInputLaw
    isProbabilityMeasure_treeInputLaw

theorem isProbabilityMeasure_normalRows (I : Type*) : IsProbabilityMeasure (normalRows I) := by
  unfold normalRows
  infer_instance

theorem measurePreserving_normalArray (a : ℕ → ℝ≥0) :
    MeasurePreserving normalArray (splitInputLaw a) (normalRows (List Bool)) :=
  ⟨measurable_normalArray,normalArray_law_eq a⟩

theorem measurePreserving_coupledSplits (a : ℕ → ℝ≥0) {n : ℕ} (y : TreeData n) :
    MeasurePreserving (coupledSplits y) (splitInputLaw a) (updatedTree (symmetricShapes a) n y) :=
  ⟨(measurable_coupledSplits n).comp measurable_prodMk_left,map_coupledSplits_eq_updatedTree a y⟩

theorem EnvelopeTight.weightedNull_weighted {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → I → ℝ} {G : Ω → I → ℝ} {r w : I → ℝ}
    (h : EnvelopeTight μ X r)
    (ht : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => X n ω i) atTop (𝓝 (G ω i)))
    (hw : ∀ i, 0 < w i) (hr : WeightedNull w r) {n : ℕ} (hn : 0 < n) :
    (∀ᵐ ω ∂μ, WeightedNull w (X n ω)) ∧ (∀ᵐ ω ∂μ, WeightedNull w (G ω)) := by
  have hh (δ) (hδ : 0 < δ) := h.exists_transfer ht hδ
  constructor
  · have hx : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 < K ∧ ∀ i, |X n ω i| ≤ K*r i := by
      apply exists_envelope (Y := X n)
      intro δ hδ
      obtain ⟨K,hK,hb,_⟩ := hh δ hδ
      exact ⟨K,hK,hb n hn⟩
    filter_upwards [hx] with ω hω
    obtain ⟨_,_,hk⟩ := hω
    exact weightedNull_of_bound hw hr hk
  have hg : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 < K ∧ ∀ i, |G ω i| ≤ K*r i := by
    apply exists_envelope (Y := G)
    intro δ hδ
    obtain ⟨K,hK,_,hb⟩ := hh δ hδ
    exact ⟨K,hK,hb⟩
  filter_upwards [hg] with ω hω
  obtain ⟨_,_,hk⟩ := hω
  exact weightedNull_of_bound hw hr hk

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C : ℝ} {w : List Bool → ℝ} {n : ℕ}

theorem ProcessRegular.support_coupled (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope) (hn : 0 < n) :
    (∀ᵐ y ∂sampleLaw P n, ∀ᵐ u ∂splitInputLaw a, WeightedNull w (sampleDraw a n (y,u))) ∧
      (∀ᵐ u ∂splitInputLaw a, WeightedNull w (bridgeHaar P (normalArray u))) := by
  have ht :=
      h.centered_tight hb hd hc hC (h.positive_shape hc) (h.summable hd hc)
        (h.absolutelyContinuous_uniformPaths hb hC)
  obtain ⟨hx,hg⟩ := ht.weightedNull_weighted (ae_tendsto_centeredDraw (h.positive_mass hc)
    (h.positive_shape hc)) hw hr hn
  constructor
  · have hm := (measurePreserving_prefix P n).prod (MeasurePreserving.id (splitInputLaw a))
    exact Measure.ae_ae_of_ae_prod (weightedNull_transfer hm (measurable_sampleDraw a n) hx)
  obtain ⟨x,hx'⟩ := (Measure.ae_ae_of_ae_prod hg).exists
  exact hx'

theorem measurable_fixedHaar (a : ℕ → ℝ≥0) (y : TreeData n) (l : List Bool) :
    Measurable (fun v => posteriorHaar a y v l) := by
  have hu (j : List Bool) : Measurable
      (fun u => binaryMass (dirichletTree Bool u) j) :=
    (Kernel.measurable_coe _ (measurableSet_binaryCell j)).ennreal_toReal
  unfold posteriorHaar haarMass
  exact measurable_const.mul ((measurable_const.mul
    ((hu (false::l)).sub (hu (true::l)))).sub measurable_const)

theorem ProcessRegular.support_laws (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope) (hn : 0 < n) :
    (∀ᵐ y ∂sampleLaw P n, ∀ᵐ v ∂updatedTree (symmetricShapes a) n y,
      WeightedNull w (posteriorHaar a y v)) ∧
    (∀ᵐ z ∂normalRows (List Bool), WeightedNull w (bridgeHaar P z)) := by
  obtain ⟨hx,hg⟩ := h.support_coupled hb hd hc hC hw hr hn
  refine ⟨?_,weightedNull_transfer (measurePreserving_normalArray a) (measurable_bridgeHaar P) hg⟩
  filter_upwards [hx] with y hy
  change ∀ᵐ u ∂splitInputLaw a, WeightedNull w (posteriorHaar a y (coupledSplits y u)) at hy
  exact weightedNull_transfer (Y := posteriorHaar a y) (measurePreserving_coupledSplits a y)
    (measurable_fixedHaar a y) hy

end NonparametricBayes

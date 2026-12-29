/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MultiscaleSupport

/-! # A conditional multiscale Bernstein–von Mises theorem on binary paths
Castillo (2017), Theorem 3, pp. 2080–2081, posterior-mean
centering, and (27), p. 2100. Compare the updated Dirichlet
tree to the explicitly constructed Gaussian bridge. The event
of separation by any test has vanishing outer sampling probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_splitInputLaw isProbabilityMeasure_normalRows

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C : ℝ} {w : List Bool → ℝ}

def multiscaleFailure (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0)
    (w : List Bool → ℝ) (δ : ℝ) (n : ℕ) :=
  {y : TreeData n | WeightedSeparated w δ
    (updatedTree (symmetricShapes a) n y) (posteriorHaar a y)
    (normalRows (List Bool)) (bridgeHaar P)}

theorem ProcessRegular.tendsto_measure_sampleLaw_multiscaleFailure (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => sampleLaw P n (multiscaleFailure P a w δ n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.tendsto_measure_sampleLaw_testFailure hb hd hc hC hw hr hδ) (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨hx,hg⟩ := h.support_coupled hb hd hc hC hw hr hn
  apply measure_mono_ae
  filter_upwards [hx] with y hy hs
  change WeightedSeparated w δ (updatedTree (symmetricShapes a) n y) (posteriorHaar a y)
    (normalRows (List Bool)) (bridgeHaar P) at hs
  exact hs.exists_pair hw (measurePreserving_coupledSplits a y) (measurePreserving_normalArray a)
    (measurable_fixedHaar a y) (measurable_bridgeHaar P) hy hg

end NonparametricBayes

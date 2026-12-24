/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitCoupling
public import NonparametricBayes.PolyaTree.BetaExpansion

/-! # Simultaneous local Gaussian limits of the posterior splits
Castillo (2017), Theorem 3, pp. 2080–2081. The strong law is
used only on countably many cells. Given positive true cell
probabilities all fixed nodes share one set of source draws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal Topology
namespace NonparametricBayes

def CorrectFrequencies (P : Measure (ℕ → Bool)) (x : ℕ → ℕ → Bool) : Prop :=
  ∀ l i, Tendsto (fun n : ℕ => (nodeCounts (prefixSample n x) l i:ℝ)/n)
    atTop (𝓝 (binaryMass P (i::l)))

theorem correctFrequencies_ae (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), CorrectFrequencies P x := by
  unfold CorrectFrequencies
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun i => ?_
  have hm := measurableSet_binaryCell (i::l)
  have hi : Integrable ((binaryCell (i::l)).indicator (1 : (ℕ → Bool) → ℝ)) P :=
    (integrable_const _).indicator hm
  have ht := sample_average_ae (f := (binaryCell (i::l)).indicator 1)
    (measurable_const.indicator hm) hi
  rw [integral_indicator_one hm] at ht
  filter_upwards [ht] with x hx
  simp only [nodeCounts,routed_count,visits_prefix,binaryMass]
  exact hx

def gaussianSplit (P : Measure (ℕ → Bool)) (z : List Bool → Bool → ℝ) (l : List Bool) :=
  splitLimit (binaryMass P (false::l)) (binaryMass P (true::l)) (z l false) (z l true)

theorem coupled_node_center {n : ℕ} (a : ℕ → ℝ≥0) (y : TreeData n) (l : List Bool) :
    posteriorSplit a y l = ((a l.length:ℝ)+nodeCounts y l false)/
      (((a l.length:ℝ)+nodeCounts y l false)+(a l.length+nodeCounts y l true:ℝ)) := by
  simp only [posteriorSplit,nodeCounts,routed_count]
  congr 1
  linarith [visits_add y l]

theorem coupled_node_left {n : ℕ} (y : TreeData n) (u : SplitSource) (l : List Bool) :
    coupledSplits y u l false = countDraw (nodeCounts y l false) (u l false)/
      (countDraw (nodeCounts y l false) (u l false)+countDraw (nodeCounts y l true) (u l true)) := by
  rw [coupledSplits,coupledNode,proportions,Fintype.sum_bool,add_comm]

theorem CorrectFrequencies.split_limit {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {x : ℕ → ℕ → Bool} (h : CorrectFrequencies P x) (hp : ∀ l, 0 < binaryMass P l)
    (a : ℕ → ℝ≥0) {u : SplitSource} (hu : GoodSource u) (l : List Bool) :
    RootExpansion (fun n => coupledSplits (prefixSample n x) u l false)
      (fun n => posteriorSplit a (prefixSample n x) l)
      (binaryTransition P l) (gaussianSplit P (normalArray u) l) := by
  have hm : binaryMass P (false::l)+binaryMass P (true::l) = binaryMass P l := by
    obtain ⟨_,_,h₁,h₂⟩ := (binaryMass_flow P).2 l
    linarith
  have hh := split_expansion (hp _) (hp _) (h l false) (h l true)
    (a l.length) (a l.length) (hu l false) (hu l true)
  rw [hm] at hh
  simp_rw [coupled_node_center,coupled_node_left]
  exact hh

end NonparametricBayes

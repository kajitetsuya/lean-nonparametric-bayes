/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfTwoGrids
public import NonparametricBayes.PolyaTree.CdfSupport

/-! # Two simultaneous split events and the empirical CDF center
Castillo (2017), Theorem 2, p. 2079. Both updates use the same
observations. Only the actual prior must represent the posterior.
The auxiliary update is evaluated as a deterministic statistic.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal unitInterval Real Topology
namespace NonparametricBayes

variable {P : Measure I} [IsProbabilityMeasure P] {a f : ℕ → ℝ≥0} {n : ℕ}
    {b d e c C A F : ℝ}

attribute [local instance] isProbabilityMeasure_map_dyadicCode
    isProbabilityMeasure_intervalPredictive

def CdfCenterClose {n : ℕ} (x : Fin n → I) (D : Measure IntervalLaw) (ε : ℝ) :=
  ∀ t, √(n:ℝ)*|intervalCdf (intervalPredictive D) t-empiricalCdf x t| ≤ ε

theorem tendsto_predictive_level {D : Measure IntervalLaw} [IsProbabilityMeasure D]
    (hs : CdfSupported n D) {y : TreeData n} (he : D.map toPaths = treeLawPosterior a n y)
    (t : I) : Tendsto (fun j => levelIntegral (binaryMass (meanPosteriorLaw a y)) j t)
      atTop (𝓝 (intervalCdf (intervalPredictive D) t)) := by
  have ht := tendsto_levelIntegral_cdf (intervalPredictive D) t
    ((absolutelyContinuous_intervalPredictive hs.1) (measure_singleton t))
  rw [intervalPredictive_map,he,bind_treeLawPosterior_eq_meanPosteriorLaw] at ht
  exact ht

def sampleSplitFailure (P : Measure I) (a : ℕ → ℝ≥0) (n : ℕ) (H : ℝ) :=
  {x : Fin n → I | ¬ CenteredSplits (P.map dyadicCode) a n H
    (posteriorSplit a (sampleCode dyadicCode n x))}

theorem sampleSplitFailure_le (P : Measure I) [IsProbabilityMeasure P] (n : ℕ)
    (ha : ∀ j, 0 < a j) {H : ℝ} (hh : 0 < H) (ht : 2*Real.exp (-(H^2/256)) ≤ 1/2) :
    sampleLaw P n (sampleSplitFailure P a n H) ≤ ENNReal.ofReal (16*Real.exp (-(H^2/256))) := by
  have he := sample_centered_splits_le (P.map dyadicCode) n ha hh ht
  have hf := measurePreserving_sampleCode P measurableEmbedding_dyadicCode.measurable n
  rw [← hf.map_eq] at he
  exact (Measure.le_map_apply hf.measurable.aemeasurable _).trans he

theorem tendsto_two_grid_sampling
    (h : ProcessRegular (P.map dyadicCode) a b d c C)
    (hg : ProcessRegular (P.map dyadicCode) f b e c C)
    (ha : ShapeCeiling a d A) (hfd : ShapeCeiling f d F) (hfe : ShapeCeiling f e F)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1)
    (hbd : b < √2*d) (hf : 1 < √2*e) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hF : 0 ≤ F)
    {L J : ℕ → ℕ} (hl : Tendsto L atTop atTop) (hj : Tendsto J atTop atTop)
    (hk : ∀ᶠ n in atTop, ScaleBracket d n (L n))
    (hm : ∀ᶠ n in atTop, ScaleBracket e n (J n))
    {prior : Measure IntervalLaw} [IsProbabilityMeasure prior]
    (hp : prior.map toPaths = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → I) IntervalLaw} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (sampleIID I n) (R n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw P n {x | ¬ CdfCenterClose x (R n x) ε}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => (not_lt_of_ge bot_le hu).elim,?_⟩
  intro u hu
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hu
  obtain ⟨H,hH,ht,he'⟩ := exists_haar_tail_choice hδ
  have hbe := hb.2.trans hf
  have hv := tendsto_twoGridCost hd he hbd hbe hf c C A F H hl hj
  filter_upwards [hk,hm,eventually_gt_atTop (0:ℕ),hv.eventually (gt_mem_nhds hε)]
    with n hkn hmn hn hvn
  have h₁ := sampleSplitFailure_le P n (h.positive_shape hc) hH ht
  have h₂ := sampleSplitFailure_le P n (hg.positive_shape hc) hH ht
  have h₃ := coded_posterior_eq (h.positive_shape hc) (h.summable hd hc)
    measurableEmbedding_dyadicCode.measurable measurableEmbedding_dyadicCode.comap_eq.symm hp
      (h.absolutelyContinuous_uniformPaths hb hC) (hR n)
  have h₄ := cdfSupported_ae h hb hd hc hC hp (hR n) hn
  refine lt_of_le_of_lt ((measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add h₁ h₂))) (lt_of_le_of_lt ?_ (he'.trans_lt hδ'))
  · filter_upwards [h₃,h₄] with x hx hs hbad
    by_contra hh
    have h₅ : CenteredSplits (P.map dyadicCode) a n H
        (posteriorSplit a (sampleCode dyadicCode n x)) :=
      Classical.byContradiction fun h' => hh (Or.inl h')
    have h₆ : CenteredSplits (P.map dyadicCode) f n H
        (posteriorSplit f (sampleCode dyadicCode n x)) :=
      Classical.byContradiction fun h' => hh (Or.inr h')
    exact hbad fun t => (sqrt_le_twoGridCost h₅ h₆ h hg ha hfd hfe hb hd he hbd hbe hc hC hA hF
      hH hn hkn hmn (tendsto_predictive_level hs hx t)).trans (le_of_lt hvn)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end NonparametricBayes

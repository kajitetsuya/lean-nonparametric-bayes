/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InputProduct
public import NonparametricBayes.PolyaTree.WeightedTruncation
public import NonparametricBayes.PolyaTree.BridgeContrasts

/-! # Posterior-mean centered multiscale coupling
Castillo (2017), Theorem 3, pp. 2080–2081. Under the product
of the sampling law and one independent source, the weighted
supremum gap vanishes in probability for every dominating weight.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal Topology ENNReal
namespace NonparametricBayes

def haarEnvelope (l : List Bool) := √(l.length+2:ℝ)

def centeredDraw (a : ℕ → ℝ≥0) (n : ℕ) (z : TreeInput) :=
  posteriorHaar a (treeRealization n z).1 (treeRealization n z).2

def limitDraw (P : Measure (ℕ → Bool)) (z : TreeInput) :=
  bridgeHaar P (normalArray z.2)

attribute [local instance] isProbabilityMeasure_splitInputLaw isProbabilityMeasure_treeInputLaw

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C : ℝ}

theorem measurable_centeredDraw (a : ℕ → ℝ≥0) (n : ℕ) (l : List Bool) :
    Measurable (fun z => centeredDraw a n z l) :=
  (measurable_posteriorHaar a n l).comp
      (measurePreserving_treeRealization (uniformPaths Bool) a n).measurable

theorem ae_tendsto_centeredDraw (hp : ∀ l, 0 < binaryMass P l) (ha : ∀ j, 0 < a j) :
    ∀ᵐ z ∂treeInputLaw P a, ∀ l,
      Tendsto (fun n => centeredDraw a n z l) atTop (𝓝 (limitDraw P z l)) := by
  unfold treeInputLaw
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · exact ae_ae_tendsto_posteriorHaar hp ha
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun l => measurableSet_tendsto_fun
    (fun n => measurable_centeredDraw a n l)
    ((measurable_bridgeHaar P l).comp (measurable_normalArray.comp measurable_snd))

theorem exists_haar_tail_choice {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ 2*exp (-(H^2/256)) ≤ 1/2 ∧ ENNReal.ofReal (32*exp (-(H^2/256))) ≤ δ := by
  have ht : Tendsto (fun H : ℝ => exp (-(H^2/256))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num))
  have h₂ := ht.const_mul 2
  have h₃ := ENNReal.tendsto_ofReal (ht.const_mul 32)
  rw [mul_zero] at h₂
  rw [mul_zero,ENNReal.ofReal_zero] at h₃
  obtain ⟨H,hH,hh,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (h₃.eventually (gt_mem_nhds hδ)))).exists
  exact ⟨H,hH,le_of_lt hh,le_of_lt he⟩

theorem ProcessRegular.centered_tight (hP : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hp : P ≪ uniformPaths Bool) :
    EnvelopeTight (treeInputLaw P a) (centeredDraw a) haarEnvelope := by
  intro δ hδ
  obtain ⟨H,hH,hh,he⟩ := exists_haar_tail_choice hδ
  refine ⟨scaleFactor b d c C H*√2,?_,?_⟩
  · unfold scaleFactor
    dsimp only
    positivity
  intro n hn
  have ht := hP.measure_compProd_sampleLaw_le hb hd hc hC hn ha hs hp hH hh
  rw [← (measurePreserving_treeRealization P a n).map_eq] at ht
  exact (Measure.le_map_apply (measurePreserving_treeRealization P a n).measurable.aemeasurable
      _).trans
    (ht.trans he)

theorem ProcessRegular.tendsto_measure_treeInputLaw_weightGap (hP : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hp : P ≪ uniformPaths Bool)
    {w : List Bool → ℝ} (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => treeInputLaw P a (weightGap w ε (centeredDraw a n) (limitDraw P)))
      atTop (𝓝 0) := by
  have ht : ∀ l, 0 < binaryMass P l := fun l =>
    pos_of_mul_pos_left (hc.trans_le (hP l).1) (by positivity)
  exact (hP.centered_tight hb hd hc hC ha hs hp).tendsto_measure_weightGap
      (measurable_centeredDraw a)
    (ae_tendsto_centeredDraw ht ha) hw hr he

end NonparametricBayes

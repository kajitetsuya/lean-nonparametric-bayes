/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveMoment

/-! # A simultaneous posterior box on all wavelet coordinates
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. The high frequency bound is on the
sampled coefficient itself. The corresponding truth is smaller
than the same cap. All low coordinates pay the scalar miss price.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw
    isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
  isMarkovKernel_dataLaw isMarkovKernel_productUpdate

def waveBox (g : Wave → ℝ) (j : ℕ) (t R : ℝ) (V : Wave → ℝ) :=
  {f : Wave → ℝ | ∀ i, if i ∈ heads j then |t*(f i-g i)| ≤ R else |f i| ≤ V i}

theorem measurableSet_waveBox (g j t R V) : MeasurableSet (waveBox g j t R V) := by
  rw [waveBox,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ heads j
  · simp only [ite_eq_left h]
    exact measurableSet_le (by fun_prop) measurable_const
  simp only [ite_eq_right h]
  exact measurableSet_le (by fun_prop) measurable_const

theorem one_le_box_cover {g f : Wave → ℝ} {j : ℕ} {t R : ℝ} {V : Wave → ℝ}
    (hf : f ∈ (waveBox g j t R V)ᶜ)
    (hh : ∀ i ∈ heads j, |t*(f i-g i)| ≤ R) :
    1 ≤ ∑' i, if i ∈ heads j then 0 else (exceed (V i)).indicator (1 : ℝ → ℝ≥0∞) (f i) := by
  have he : ∃ i ∉ heads j, V i < |f i| := by
    by_contra! h
    apply hf
    intro i
    split
    · exact hh _ ‹_›
    exact h _ ‹_›
  obtain ⟨i,hi,hv⟩ := he
  refine le_trans ?_ (le_tsum (f := fun k => if k ∈ heads j then 0 else
    (exceed (V k)).indicator (1 : ℝ → ℝ≥0∞) (f k)) i)
  rw [ite_eq_right hi,indicator_of_mem (show f i ∈ exceed (V i) from hv)]
  exact le_rfl

variable {H : Measure ℝ} [IsProbabilityMeasure H] {g s a : Wave → ℝ}
    {x q β L t R u b : ℝ}

theorem wave_box_error_le (hq : 1 ≤ q) (hb : 0 < β) (hl : 1 ≤ L) (hx : 0 < x)
    (ha : ∀ i, 1 ≤ a i)
    (hr : ∀ i ∈ heads (firstAbove x), Resolves H t (s i) (g i) (a i) R u)
    (hs : ∀ i, x ≤ waveFreq i → |s i| ≤ waveFreq i ^ (-(1/2+(β+1/q))) ∧ |t*s i| ≤ b)
    (hg : ∀ i, x ≤ waveFreq i → 4*(a i)^2*|g i| ≤ cap β L x (waveFreq i)) :
    (∫⁻ y, productUpdate (productPrior H s) (fun _ => t) y
      (waveBox g (firstAbove x) t R (fun i => cap β L x (waveFreq i)))ᶜ
      ∂dataLaw (fun _ => t) g) ≤
      (∑' i, noiseCost (a i)) + ((heads (firstAbove x)).card * ENNReal.ofReal (exp (-u)) +
        highFactor H b q * ENNReal.ofReal ((L^3)⁻¹) * dyadPrice (β/2)) := by
  let F := heads (firstAbove x)
  let V := fun i => cap β L x (waveFreq i)
  have hi (i) (h : i ∉ (↑F : Set Wave)) : x ≤ waveFreq i :=
    (lt_dyad x).le.trans (dyad_mono (le_of_not_gt (mt (mem_heads_iff_fst_lt _ i).mpr h)))
  have hf (i) (h : i ∉ (↑F : Set Wave)) (f : ℝ)
      (he : (exceed (V i)).indicator (1 : ℝ → ℝ≥0∞) f ≠ 0) : f ∈ spill (a i) (g i) := by
    have hh : V i < |f| := by
      by_contra hu
      exact he (indicator_of_notMem (show f ∉ exceed (V i) from hu) _)
    exact le_trans (hg i (hi i h)) hh.le
  refine (frequency_split_le (H := H) (S := s) (G := g) (T := fun _ => t) (b := b) (u := u)
    (measurableSet_waveBox g (firstAbove x) t R V).compl (↑F) a (fun _ => R) ha hr
    (fun i h => (hs i (hi i h)).2) (fun i => (exceed (V i)).indicator 1)
    (fun _ _ => measurable_const.indicator (measurableSet_exceed _)) hf
    (fun _ h hh => by simpa only [Finset.mem_coe] using one_le_box_cover h hh)).trans ?_
  simp only [Finset.mem_coe]
  let U := fun i => (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) *
    ∫⁻ f, (exceed (V i)).indicator (1 : ℝ → ℝ≥0∞) f ∂scaleLaw H (s i))
  refine add_le_add le_rfl (le_trans ?_ (add_le_add le_rfl
    (tsum_ite_mem_le_highFactor H hq hb hl hx b (fun i h => (hs i h).1))))
  refine le_trans ?_ ((split_cost_eq F u U).le.trans (add_le_add le_rfl ?_))
  · refine tsum_le_tsum fun i => ?_
    by_cases hi : i ∈ F <;> simp [hi,U]
  refine tsum_le_tsum fun i => ?_
  unfold F U V
  by_cases hi : i ∈ heads (firstAbove x) <;> simp [hi]

end NonparametricBayes.HeavyTailedSeries

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.TiltOracle

/-! # Model prices and omitted prior mass
Han, arXiv:1704.07513v3, Theorem 2.3, (2.6)–(2.10), PDF pp. 7–8. Selection can
use any set of labels whose conditional laws are supported on the
chosen sieve. The complement is charged in full.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {I Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {p : I → ℝ≥0∞} {F : I → Measure Θ} [∀ i, IsProbabilityMeasure (F i)]
    {π : Measure Θ} {P : Measure X} {K : Θ → Measure X}

theorem price_escape_le {S : Set Θ} (hs : MeasurableSet S)
    (hπ : π = Measure.sum (fun i => p i • F i)) (J : Set I)
    (hj : ∀ i ∈ J, F i Sᶜ = 0) :
    π Sᶜ ≤ ∑' i, Jᶜ.indicator p i := by
  rw [hπ,Measure.sum_apply _ hs.compl]
  refine tsum_le_tsum fun i => ?_
  rw [smul_apply,smul_eq_mul]
  by_cases h : i ∈ J
  · rw [hj _ h,mul_zero];exact bot_le
  rw [indicator_of_mem (mem_compl h)]
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

theorem tsum_indicator_le_layerDecay {D : I → ℝ} {q : I → ℝ≥0∞}
    (hp : ∀ i, p i ≤ layerDecay (D i) * q i) (hq : (∑' i, q i) ≤ 1) (v : ℝ) :
    (∑' i, {i | D i ≤ v}ᶜ.indicator p i) ≤ layerDecay v := by
  refine le_trans (b := ∑' i, layerDecay v * q i) (tsum_le_tsum ?_) ?_
  · intro i
    by_cases h : D i ≤ v
    · rw [indicator_of_notMem (not_not.mpr h)];exact bot_le
    rw [indicator_of_mem (show i ∈ {i | D i ≤ v}ᶜ from h)]
    exact (hp i).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge h)))) le_rfl)
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul' le_rfl hq).trans_eq (mul_one _)

omit [∀ i, IsProbabilityMeasure (F i)] in
theorem tiltWitness_price (hπ : π = Measure.sum (fun i => p i • F i))
    {W : Set Θ} (hw : MeasurableSet W) (i : I) {a b B T : ℝ}
    (ha : layerDecay a ≤ p i) (hb : layerDecay b ≤ F i W) (ht : a+b ≤ T)
    (hg : ∀ θ ∈ W, ∃ r : ℝ, 0 < r ∧ LogTilt P (K θ) r (r*B-T)) :
    TiltWitness P K π W B T := by
  refine ⟨hw,?_,hg⟩
  rw [hπ,Measure.sum_apply _ hw]
  refine le_trans ?_ (le_tsum (f := fun j => (p j • F j) W) i)
  rw [smul_apply,smul_eq_mul]
  refine le_trans ?_ (mul_le_mul' ha hb)
  unfold layerDecay
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

theorem not_tsum_indicator_compl_le_layerDecay {J : I → Set I} {k : I} (hk : 0 < p k)
    {v : I → ℝ} (hv : ∀ t : ℝ, ∃ m, k ∉ J m ∧ t ≤ v m) :
    ¬ ∀ m, (∑' i, (J m)ᶜ.indicator p i) ≤ layerDecay (v m) := by
  intro h
  have hz : Tendsto layerDecay atTop (nhds 0) := by
    unfold layerDecay
    simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hk))
  obtain ⟨m,hm,hu⟩ := hv t
  have he := (le_tsum (f := (J m)ᶜ.indicator p) k).trans (h m)
  rw [indicator_of_mem (mem_compl hm)] at he
  exact (not_lt_of_ge he) (ht _ hu)

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakSeriesSupport

/-! # Sharp logarithmic Sobolev contraction without finite moments
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. The threshold is in squared loss.
A fixed multiple suffices under a density lower envelope and
weak tail bound, including the infinite and truncated sequences.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_directData isMarkovKernel_directUpdate

variable {β C p D d E A : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
    {s : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    {R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)} [∀ n, IsMarkovKernel (R n)]

theorem tendsto_sharp_series (hb : 0 < β) (hf : IntervalFloor H C p) (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d) (hs : HeadFloor s D d)
    (hh : WeakTail H A) (hu : TailWindow s β (d*p))
    (hE : 0 ≤ E)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E)
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n))) (directData n) (R n))
    {B : ℕ → ℝ} (hB : ∀ᶠ n in atTop, sharpFactor β C p D E ≤ B n) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (B n*sharpRate β (d*p) n) < sequenceLoss g f}
      ∂directData n g) atTop (𝓝 0) := by
  obtain ⟨hi,hg'⟩ := seriesPower_ne_top_and_abs_le hb hg
  have hz := tendsto_sharp_exception hb hf hc hp hD hd hs hg' hh hu
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdp : 0 < d*p := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_weak_versions_ae_eq hb hh hu hi R hr,hB,eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop 1),logDimension_bounds hb hdp,
    sobWindow_bounds hb hdp] with n he hB' hn hl hx hw
  refine lintegral_mono_ae ?_
  filter_upwards [he] with y hy
  rw [hy]
  refine measure_mono ?_
  intro f h
  by_contra hf'
  have hL : 1 ≤ log n := hl
  have hq : 0 ≤ sharpRate β (d*p) n := by
    have := zero_le_one.trans hL
    unfold sharpRate;positivity
  exact (not_le_of_gt h) ((sharp_loss_le hb hc hD hE hg hn hL hdp hx.1 hw.2.2.2 hf').trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB' hq)))

theorem tendsto_sharp_adaptation (hb : 0 < β) (hf : IntervalFloor H C p) (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hd : 1 ≤ d) (hs : HeadFloor s D d)
    (hh : WeakTail H A) (hu : TailWindow s β (d*p))
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n))) (directData n) (R n))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (B n*sharpRate β (d*p) n) < sequenceLoss g f}
      ∂directData n g) atTop (𝓝 0) := by
  have he (i) : 0 ≤ frequencyWeight β i*(g i)^2 := by unfold frequencyWeight;positivity
  exact tendsto_sharp_series hb hf hc hp hD hd hs hh hu (tsum_nonneg he)
    (ENNReal.ofReal_tsum_of_nonneg he hg).symm.le hr (hB.eventually (eventually_ge_atTop _))

theorem tendsto_fast_adaptation (hb : 0 < β) (hf : IntervalFloor H C p) (hc : 0 ≤ C)
    (hp : 1 ≤ p) (hd : 1 < d) (hh : WeakTail H A)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (fastScale d n)))
      (directData n) (R n))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (B n*sharpRate β (d*p) n) < sequenceLoss g f}
      ∂directData n g) atTop (𝓝 0) :=
  tendsto_sharp_adaptation hb hf hc hp zero_le_one hd.le (headFloor_fastScale hd) hh
    (tailWindow_fastScale hb hd hp) hg hr hB

theorem tendsto_flat_adaptation (hb : 0 < β) (hf : IntervalFloor H C 1) (hc : 0 ≤ C)
    {a : ℝ} (ha : 2 ≤ a) (hh : WeakTail H A)
    (hg : Summable (fun i => frequencyWeight β i*(g i)^2))
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (flatScale a n)))
      (directData n) (R n))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (B n*sharpRate β 1 n) < sequenceLoss g f}
      ∂directData n g) atTop (𝓝 0) := by
  simpa only [one_mul] using tendsto_sharp_adaptation hb hf hc le_rfl (by linarith : 0 ≤ a)
    le_rfl (headFloor_flatScale (by linarith : 0 ≤ a)) hh (tailWindow_flatScale hb ha) hg hr hB

end NonparametricBayes.HeavyTailedSeries

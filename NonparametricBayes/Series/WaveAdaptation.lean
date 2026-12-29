/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveEnvelope

/-! # Uniform adaptation with heavy-tailed wavelet series
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. The measurable envelope works at the
smaller base n^{-β/(2β+1)} and log exponent p+3. The pointwise
tail comparison uses a nonnegative integral without requiring
a measurable supremum on an arbitrary evaluation set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_waveData

variable {X : Type*} {ψ : Wave → X → ℝ} {g : Wave → ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
    {β C M p D q : ℝ} {s : ℕ → Wave → ℝ}
    {R : ℕ → Kernel (Wave → ℝ) (Wave → ℝ)} [∀ n, IsMarkovKernel (R n)]

theorem tendsto_wave_envelope (hψ : Localized ψ C) (hb : 0 < β) (hq : 1 ≤ q)
    (hg : RegularWave g β M) (hs : Fits waveFreq s (β+1/q))
    (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p) (hm : moment H q ≠ ∞)
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (waveData n) (R n)) :
    Tendsto (fun n => ∫⁻ y, R n y (waveEnvelope ψ g (radius β 0 (p+1) n)) ∂waveData n g)
      atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_wave_box hb hq hg hs hf hd hp hm R hr) (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1),
    ht'.eventually (eventually_ge_atTop M),ht.eventually (eventually_ge_atTop (waveSlack β C))]
    with n hn hl hM hu
  exact lintegral_mono fun _ => measure_mono fun _ h hh =>
    notMem_waveEnvelope hψ hg hn hl hp hb hM hu hh h

/-- The coefficients whose synthesized function differs from that of `g` by more than `r` at some
point. -/
def uniformBad (ψ : Wave → X → ℝ) (g : Wave → ℝ) (r : ℝ) :=
  {f | ∃ z, r < |synthesize ψ f z-synthesize ψ g z|}

omit [∀ n, IsMarkovKernel (R n)] in
theorem tendsto_wave_transfer (hψ : Localized ψ C) (hb : 0 < β) (hg : RegularWave g β M)
    {r : ℕ → ℝ} (h : Tendsto (fun n => ∫⁻ y, R n y (waveEnvelope ψ g (r n)) ∂waveData n g)
      atTop (𝓝 0)) {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, r n ≤ u n) :
    Tendsto (fun n => ∫⁻ y, R n y (uniformBad ψ g (u n)) ∂waveData n g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hu] with n hn
  refine lintegral_mono fun _ => measure_mono ?_
  rintro f ⟨z,hz⟩
  by_contra he
  exact hz.not_ge ((summable_row_and_abs_synthesize_le (hψ.summable_row hb hg) he z).2.trans hn)

/-- The supremum-norm rate `(log n / n) ^ (β / (2 * β + 1))` times `(log n) ^ (p + 3)`. -/
def waveRate (β p : ℝ) (n : ℕ) :=
  (log n)^(p+3)*(log n/n)^(β/(2*β+1))

theorem eventually_radius_le_waveRate (hb : 0 < β) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, radius β 0 (p+1) n ≤ waveRate β p n := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 1)] with n hn hl
  have hL : 1 ≤ log n := hl
  have hp : 0 < log n := by linarith
  rw [radius,waveRate,show p+1+2 = p+3 by ring,baseRate,mul_zero,add_zero,
    neg_div,rpow_neg (by positivity),div_rpow hp.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) (one_le_rpow hL (by positivity))) (by positivity)

theorem adaptive_contraction_supNorm (hψ : Localized ψ C) (hb : 0 < β) (hq : 1 ≤ q)
    (hg : RegularWave g β M)
    {h : ℝ → ℝ} (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x)))
    (hd : 0 ≤ D) (hp : 1 ≤ p) (hsy : ∀ x, h |x| = h x)
    (hl : ∀ x, 0 ≤ x → 0 < h x ∧ log (1/h x) ≤ logPrice D p x)
    (hm : moment H q ≠ ∞)
    {α : ℝ} (ha : β+1/q ≤ α) (hs : s ∈ variants waveFreq (log 2)⁻¹ α)
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (waveData n) (R n)) :
    Tendsto (fun n => ∫⁻ y, R n y (uniformBad ψ g (waveRate β p n)) ∂waveData n g)
      atTop (𝓝 0) := by
  have hc := inv_pos.mpr (log_pos (by norm_num : (1:ℝ) < 2))
  have hx := fits_variants_fit wave_ge hc (by positivity : 0 ≤ β+1/q) ha hs
  exact tendsto_wave_transfer hψ hb hg
    (tendsto_wave_envelope hψ hb hq hg hx (intervalFloor_log_density hh hd (by linarith) hsy hl)
      hd hp hm hr) (eventually_radius_le_waveRate hb p)

end NonparametricBayes.HeavyTailedSeries

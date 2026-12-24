/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SobolevSupport

/-! # Direct and inverse contraction with oversmoothed coefficient laws
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. The frequency is i+1 and data
are in standard noise units. The exponent p in the log density
floor equals 1+κ. The loss radius uses log power p+2.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] scale_probability productPrior_prob data_markov product_markov

variable {H : Measure ℝ} [IsProbabilityMeasure H]
    {β ν c C D E p : ℝ} {κ g : ℕ → ℝ} {s : ℕ → ℕ → ℝ}

def totalError (β : ℝ) (F : ℝ≥0∞) (n : ℕ) :=
  (∑' i, noiseCost (noiseLevel n (freq i))) +
    (ENNReal.ofReal (1/(n:ℝ)) + F*ENNReal.ofReal (1/(2*β*(log n)^2)))

theorem totalError_zero (hb : 0 < β) {F : ℝ≥0∞} (hf : F ≠ ∞) :
    Tendsto (totalError β F) atTop (𝓝 0) := by
  have hz := noise_sum_zero freq freq_ge freq_sq_summable
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
    (tendsto_log_atTop.comp hn)).const_mul_atTop (by positivity : 0 < 2*β)
  have h₁ : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)
  have h₂ : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(2*β*(log n)^2))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  have he := hz.add (h₁.add (ENNReal.Tendsto.const_mul h₂ (Or.inr hf)))
  rw [mul_zero,zero_add,zero_add] at he
  exact he

omit [IsProbabilityMeasure H] in
theorem factor_finite (hf : IntervalFloor H D p) {q : ℝ} (hh : moment H q ≠ ∞) (C : ℝ) :
    highFactor H C q ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hf.reserve C).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh)

theorem heavy_row (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal freq κ ν c C)
    (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p)
    (hs : Fits freq s β) (hE : 0 ≤ E)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E) :
    ∀ᶠ n in atTop,
      (∫⁻ y, productUpdate (productPrior H (s n)) (sensitivity κ n) y
        {f | ENNReal.ofReal ((radius β ν p n)^2) < sequenceLoss g f}
        ∂dataLaw (sensitivity κ n) g) ≤ totalError β (highFactor H C 2) n := by
  have h := (sobolev_energy hb hg).2
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp ht
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 4),
    ht'.eventually (eventually_ge_atTop (overhead β ν c E)),
    resolves_head hf hd hp op hv freq_ge hs h,calibrated_tail hb hv op hs]
    with n hn hl hk hlo hhi
  have hL : 0 < log n := by linarith
  have hr : 0 < baseRate β ν n := by unfold baseRate;positivity
  have he := base_budget hb hv hp hn (by linarith) op hE hg hk
  have ha (i) : 1 ≤ noiseLevel n (freq i) := (noiseLevel_le hl (freq_ge i)).1
  have ho (i) (hi : i ≥ cutoff β ν n) := hhi i (cut_high hi)
  refine (frequency_risk (H := H) (s := s n) (b := C) (u := 2*log n) _ ha
    (fun i _ => op.nonzero freq_ge hn i)
    (fun i hi => hlo i (cut_low hb hv hn (Finset.mem_range.mp hi)).1)
    (fun i hi => (ho i (le_of_not_gt (mt Finset.mem_range.mpr hi))).2)
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top he).trans ?_
  rw [Finset.card_range,mul_assoc]
  exact add_le_add le_rfl (add_le_add (low_budget hn (cutoff_bounds hb hv hn).2.1)
    (mul_le_mul' le_rfl (spill_budget hb hL hr
      (high_prior_energy hb hv hn (fun i hi => (ho i hi).1)))))

theorem sobolev_limit (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal freq κ ν c C)
    (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p) (hH : moment H 2 ≠ ∞)
    (hs : Fits freq s β) (hE : 0 ≤ E)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (dataLaw (sensitivity κ n)) (R n)) :
    Tendsto (fun n => ∫⁻ y, R n y {f | ENNReal.ofReal (radius β ν p n) < sequenceDistance g f}
      ∂dataLaw (sensitivity κ n) g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (totalError_zero hb (factor_finite hf hH C)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [inverse_versions hb hv op hs hH (sobolev_energy hb hg).1 R hr,
    heavy_row hb hv op hf hd hp hs hE hg,eventually_gt_atTop (0:ℕ)] with n he hu hn
  refine le_trans (lintegral_mono_ae ?_) hu
  filter_upwards [he] with y hy
  rw [hy]
  apply measure_mono
  intro f hf'
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast show 1 ≤ n from hn)
  have hd' : 0 ≤ radius β ν p n := by unfold radius baseRate;positivity
  change ENNReal.ofReal (radius β ν p n) < sequenceDistance g f at hf'
  rw [mem_ofPred_eq,ENNReal.ofReal_pow hd',← sequenceDistance_sq]
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
  exact ENNReal.rpow_lt_rpow hf' (by norm_num)

end NonparametricBayes.HeavyTailedSeries

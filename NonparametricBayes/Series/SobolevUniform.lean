/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavySobolev

/-! # Heavy-tailed adaptation uniformly over Sobolev balls
The supremum over the truths in a ball is inside the limit. A generalization of
`tendsto_lintegral_dataLaw`, after Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp.
7–9. The error bound depends on the truth through the ball only.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_dataLaw isMarkovKernel_productUpdate
section
variable {I : Type*} {k κ : I → ℝ} {s : ℕ → I → ℝ} {H : Measure ℝ}
    {β ν c C D M p : ℝ}
variable [IsProbabilityMeasure H]
omit [IsProbabilityMeasure H] in
theorem resolves_head_uniform (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p)
    (op : Diagonal k κ ν c C) (hv : 0 ≤ ν) (hk : ∀ i, 1 ≤ k i)
    (hs : Fits k s β) :
    ∀ᶠ n : ℕ in atTop, ∀ g : I → ℝ, (∀ i, |g i| ≤ M) → ∀ i, k i ≤ n →
      Resolves H (sensitivity κ n i) (s n i) (g i)
        (noiseLevel n (k i)) (headRadius p (log n)) (2*log n) := by
  obtain ⟨L,hl,he⟩ := hs.1
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [he,resolves_low (G := M) hf hd hp hl,ht.eventually (eventually_ge_atTop C)]
    with n hn hr hu
  intro g hg i hi
  refine hr _ _ _ _ (hk i) hi (hg i) (hn i hi).1 ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hn i hi).2).trans
    ((op.abs_sensitivity_le_sqrt_mul hk hv n i).trans ?_)
  exact (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))
end
variable {H : Measure ℝ} [IsProbabilityMeasure H]
    {β ν c C D E p : ℝ} {κ : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
theorem eventually_heavy_row_uniform_le (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal freq κ ν c C)
    (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p)
    (hs : Fits freq s β) (hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ → ℝ, (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E →
      (∫⁻ y, productUpdate (productPrior H (s n)) (sensitivity κ n) y
        {f | ENNReal.ofReal ((radius β ν p n)^2) < sequenceLoss g f}
        ∂dataLaw (sensitivity κ n) g) ≤ totalError β (highFactor H C 2) n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp ht
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 4),
    ht'.eventually (eventually_ge_atTop (overhead β ν c E)),
    resolves_head_uniform (M := |E|+1) hf hd hp op hv freq_ge hs,eventually_calibrated_tail_le hb hv
      op hs]
    with n hn hl hk hlo' hhi
  intro g hg
  have hlo := hlo' g (seriesPower_ne_top_and_abs_le hb hg).2
  have hL : 0 < log n := by linarith
  have hr : 0 < baseRate β ν n := by unfold baseRate;positivity
  have he := base_budget_le hb hv hp hn (by linarith) op hE hg hk
  have ha (i) : 1 ≤ noiseLevel n (freq i) := (noiseLevel_le hl (freq_ge i)).1
  have ho (i) (hi : i ≥ cutoff β ν n) := hhi i (effective_le_freq hi)
  refine (frequency_risk_le (H := H) (s := s n) (b := C) (u := 2*log n) _ ha
    (fun i _ => op.sensitivity_ne_zero freq_ge hn i)
    (fun i hi => hlo i (cut_low_le hb hv hn (Finset.mem_range.mp hi)).1)
    (fun i hi => (ho i (le_of_not_gt (mt Finset.mem_range.mpr hi))).2)
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top he).trans ?_
  rw [Finset.card_range,mul_assoc]
  exact add_le_add le_rfl (add_le_add (low_budget_le hn (cutoff_bounds hb hv hn).2.1)
    (mul_le_mul' le_rfl (spill_budget_le hb hL hr
      (high_prior_energy_le hb hv hn (fun i hi => (ho i hi).1)))))

theorem tendsto_iSup_lintegral_dataLaw (hb : 0 < β) (hv : 0 ≤ ν) (op : Diagonal freq κ ν c C)
    (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p) (hH : moment H 2 ≠ ∞)
    (hs : Fits freq s β) (hE : 0 ≤ E)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (dataLaw (sensitivity κ n)) (R n)) :
    Tendsto (fun n => ⨆ g ∈ {g : ℕ → ℝ | (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E},
      ∫⁻ y, R n y {f | ENNReal.ofReal (radius β ν p n) < sequenceDistance g f}
        ∂dataLaw (sensitivity κ n) g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_totalError hb (highFactor_ne_top hf hH C)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hr,eventually_calibrated_tail_le hb hv op hs,
    eventually_heavy_row_uniform_le hb hv op hf hd hp hs hE,eventually_gt_atTop (0:ℕ)] with n h hn₁
      hu hn
  refine iSup₂_le fun g hg => ?_
  have he₁ := scale_energy_ne_top (cutoff_bounds hb hv hn).1 hb (w := s n) (fun i hi =>
    (hn₁ i (effective_le_freq hi)).1)
  have hh := op.abs_sensitivity_le_sqrt_mul freq_ge hv n
  have he := product_versions_ae_eq _ _ h (ae_energy_ne_top (by norm_num) le_rfl he₁ hH hh)
    (energy_ne_top (by norm_num) le_rfl (seriesPower_ne_top_and_abs_le hb hg).1 hh)
  refine le_trans (lintegral_mono_ae ?_) (hu g hg)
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

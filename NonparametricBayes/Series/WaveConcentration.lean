/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveVersions

/-! # Simultaneous posterior contraction on wavelet coefficients
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. All coordinates lie in a two-scale
box except for a posterior event of vanishing expected probability.
This holds for every regular conditional posterior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw
    isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
  isMarkovKernel_dataLaw isMarkovKernel_productUpdate isMarkovKernel_waveData

variable {β q p D M : ℝ} {s : ℕ → Wave → ℝ} {g : Wave → ℝ} {H : Measure ℝ}
    [IsProbabilityMeasure H]

theorem card_heads_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ n) :
    (heads (firstAbove x)).card * ENNReal.ofReal (exp (-(2*log n))) ≤
      2*ENNReal.ofReal (1/(n:ℝ)) := by
  have he : ((heads (firstAbove x)).card:ℝ≥0∞) ≤ 2*(n:ℝ≥0∞) := by
    exact_mod_cast (card_heads_le_two_mul hx).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  refine (mul_le_mul' he le_rfl).trans ?_
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (low_budget_le hn le_rfl)

theorem eventually_wave_box_row_le (hb : 0 < β) (hq : 1 ≤ q) (hg : RegularWave g β M)
    (hs : Fits waveFreq s (β+1/q)) (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p) :
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ y, productUpdate (productPrior H (s n)) (fun _ => √(n:ℝ)) y
        (waveRegion g β p n)ᶜ ∂waveData n g) ≤ waveError β (highFactor H 1 q) n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := resolves_head hf hd hp diagonal_waveFreq le_rfl wave_ge hs (hg.wave_bounded_le hb)
  obtain ⟨B,hB⟩ := hs.2
  have he := tendsto_effective hb (le_refl 0)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (4*(2+(β/4)⁻¹)^2*M)),hlo,
    he.eventually (eventually_ge_atTop B)] with n hn hl hc hr hi
  obtain ⟨hx,hu⟩ := effective_bounds hb (le_refl 0)
    (by exact_mod_cast show 1 ≤ n from hn : 1 ≤ (n:ℝ))
  have hp' := zero_lt_one.trans_le hx
  refine (wave_box_error_le (H := H) (s := s n) (u := 2*log n) (b := 1)
    (a := fun i => noiseLevel n (waveFreq i)) (R := headRadius p (log n))
    (g := g) (t := √(n:ℝ)) hq hb (by linarith : 1 ≤ log n) hp'
    (fun i => (noiseLevel_le hl (wave_ge i)).1) ?_ ?_ ?_).trans ?_
  · intro i hh
    have he' := hr i ((dyad_le ((mem_heads_iff_fst_lt _ _).mp hh)).trans hu)
    simpa [sensitivity,waveOp] using he'
  · intro i hh
    have hm := hB n i (hi.trans hh)
    refine ⟨hm,?_⟩
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    have hu' : |s n i| ≤ waveFreq i^(-(1/2+β)) :=
      hm.trans (rpow_le_rpow_of_exponent_le (wave_ge i) (by linarith [one_div_pos.mpr (by linarith : 0 < q)]))
    have h := effective_high_le hb (le_refl 0) (by positivity : 0 < (n:ℝ)) hh
    rw [neg_zero,rpow_zero,mul_one] at h
    exact (mul_le_mul_of_nonneg_left hu' (sqrt_nonneg _)).trans h
  · exact fun i h => sq_noiseLevel_le_cap hb hp' hu (by linarith) (wave_ge i) h (hg.2 i) hc
  exact add_le_add le_rfl (add_le_add (card_heads_le hn hx hu) le_rfl)

theorem tendsto_wave_box (hb : 0 < β) (hq : 1 ≤ q) (hg : RegularWave g β M)
    (hs : Fits waveFreq s (β+1/q)) (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p)
    (hm : moment H q ≠ ∞)
    (R : ℕ → Kernel (Wave → ℝ) (Wave → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n)))
      (waveData n) (R n)) :
    Tendsto (fun n => ∫⁻ y, R n y (waveRegion g β p n)ᶜ ∂waveData n g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_waveError hb (highFactor_ne_top hf hm 1)) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hr,eventually_wave_box_row_le hb hq hg hs hf hd hp] with n hn hu
  refine le_trans (lintegral_mono_ae ?_) hu
  filter_upwards [wave_versions_ae_eq hb hq hg hs hm hn] with y hy
  rw [hy]

end NonparametricBayes.HeavyTailedSeries

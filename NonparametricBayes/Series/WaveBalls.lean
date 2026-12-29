/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SobolevUniform
public import NonparametricBayes.Series.WaveAdaptation

/-! # Wavelet adaptation uniformly over balls of regular functions
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10, with the supremum over the truths in a ball of regular
functions inside the limit. A generalization of `adaptive_contraction_supNorm`. The loss is the supremum loss.
The set of functions with a large loss need not be measurable, and then its posterior mass is an outer measure and its
integral over the data is a lower integral, as in `adaptive_contraction_supNorm`.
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

variable {X : Type*} {ψ : Wave → X → ℝ} {β q p C D M : ℝ} {s : ℕ → Wave → ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

/-- The error of the product update for all regular truths. -/
theorem eventually_wave_row_uniform_le (hb : 0 < β) (hq : 1 ≤ q)
    (hs : Fits waveFreq s (β+1/q)) (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Wave → ℝ, RegularWave g β M →
      (∫⁻ y, productUpdate (productPrior H (s n)) (fun _ => √(n:ℝ)) y
        (waveRegion g β p n)ᶜ ∂waveData n g) ≤ waveError β (highFactor H 1 q) n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := resolves_head_uniform (M := M) hf hd hp diagonal_waveFreq le_rfl wave_ge hs
  obtain ⟨B,hB⟩ := hs.2
  have he := tendsto_effective hb (le_refl 0)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (4*(2+(β/4)⁻¹)^2*M)),hlo,
    he.eventually (eventually_ge_atTop B)] with n hn hl hc hr₀ hi g hg
  have hr := hr₀ g (hg.wave_bounded_le hb)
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

/-- Adaptation in the supremum loss, uniformly over a ball of regular functions. -/
theorem tendsto_iSup_lintegral_waveData (hψ : Localized ψ C) (hb : 0 < β) (hq : 1 ≤ q)
    (hs : Fits waveFreq s (β+1/q)) (hf : IntervalFloor H D p) (hd : 0 ≤ D) (hp : 1 ≤ p) (hm : moment H q ≠ ∞)
    {R : ℕ → Kernel (Wave → ℝ) (Wave → ℝ)} [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ᶠ n in atTop, IsPosterior (Measure.infinitePi (productPrior H (s n))) (waveData n) (R n)) :
    Tendsto (fun n => ⨆ g ∈ {g : Wave → ℝ | RegularWave g β M},
      ∫⁻ y, R n y (uniformBad ψ g (waveRate β p n)) ∂waveData n g) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_waveError hb (highFactor_ne_top hf hm 1)) (.of_forall fun _ => bot_le) ?_
  filter_upwards
      [hr,eventually_wave_row_uniform_le (M := M) hb hq hs hf hd hp,eventually_gt_atTop (0:ℕ),
        ht.eventually (eventually_ge_atTop 1),
    ht'.eventually (eventually_ge_atTop M),ht.eventually
      (eventually_ge_atTop (waveSlack β C)),eventually_radius_le_waveRate hb p]
    with n hr' hu hn hl hM hc hv
  refine iSup₂_le fun g hg => le_trans (lintegral_mono_ae ?_) (hu g hg)
  filter_upwards [wave_versions_ae_eq hb hq hg hs hm hr'] with y hy
  rw [← hy]
  refine measure_mono fun f hz h => ?_
  obtain ⟨z,hz⟩ := hz
  have he : f ∉ waveEnvelope ψ g (radius β 0 (p+1) n) :=
      fun he => notMem_waveEnvelope hψ hg hn hl hp hb hM hc h he
  exact hz.not_ge ((summable_row_and_abs_synthesize_le (hψ.summable_row hb hg) he z).2.trans hv)

end NonparametricBayes.HeavyTailedSeries

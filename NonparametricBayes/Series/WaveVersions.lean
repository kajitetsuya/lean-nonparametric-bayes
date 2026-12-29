/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveBox

/-! # Posterior versions and wavelet box limits
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. The prior need not have a second
moment. Version transfer uses p = min(q,2), while the high
coordinate bound continues to use the full power q.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology
attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw
    isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
  isMarkovKernel_dataLaw isMarkovKernel_productUpdate

def waveOp : Wave → ℝ := fun _ => 1

theorem diagonal_waveFreq : Diagonal waveFreq waveOp 0 1 1 := by simp [Diagonal,waveOp]

/-- The sampling kernel of wavelet coefficients with sample size `n`. -/
def waveData (n : ℕ) := dataLaw (fun _ : Wave => √(n:ℝ))

theorem isMarkovKernel_waveData (n) : IsMarkovKernel (waveData n) := isMarkovKernel_dataLaw _

attribute [local instance] isMarkovKernel_waveData

variable {β q p D M : ℝ} {s : ℕ → Wave → ℝ} {g : Wave → ℝ} {H : Measure ℝ}
    [IsProbabilityMeasure H]

theorem wave_versions_ae_eq (hb : 0 < β) (hq : 1 ≤ q) (hg : RegularWave g β M)
    (hs : Fits waveFreq s (β+1/q)) (hm : moment H q ≠ ∞)
    {n : ℕ} {R : Kernel (Wave → ℝ) (Wave → ℝ)} [IsMarkovKernel R]
    (hr : IsPosterior (Measure.infinitePi (productPrior H (s n))) (waveData n) R) :
    R =ᵐ[waveData n g] productUpdate (productPrior H (s n)) (fun _ => √(n:ℝ)) := by
  have hu (i : Wave) : |(fun _ : Wave => √(n:ℝ)) i| ≤ √(n:ℝ) := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
  have hf : seriesPower 2 g ≠ ∞ := wave_decay_ne_top zero_lt_two
    (by linarith : 1 < (1/2+β)*2) hg.1 0 (fun i _ => hg.2 i)
  exact product_versions_ae_eq _ _ hr (ae_energy_ne_top (le_min hq (by norm_num)) (min_le_right _ _)
    (wave_power_ne_top hb hq hs n) (moment_ne_top (by positivity) (min_le_left _ _) hm) hu)
      (energy_ne_top (by norm_num) le_rfl hf hu)

def waveRegion (g : Wave → ℝ) (β p : ℝ) (n : ℕ) :=
  let x := effective β 0 n
  waveBox g (firstAbove x) (√(n:ℝ)) (headRadius p (log n))
    (fun i => cap β (log n) x (waveFreq i))

theorem measurableSet_waveRegion (g β p n) : MeasurableSet (waveRegion g β p n) :=
  measurableSet_waveBox _ _ _ _ _

def waveError (β : ℝ) (F : ℝ≥0∞) (n : ℕ) :=
  (∑' i, noiseCost (noiseLevel n (waveFreq i))) + (2*ENNReal.ofReal (1/(n:ℝ)) +
    F*ENNReal.ofReal (((log n)^3)⁻¹)*dyadPrice (β/2))

theorem tendsto_waveError (hb : 0 < β) {F : ℝ≥0∞} (hf : F ≠ ∞) :
    Tendsto (waveError β F) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp
    (tendsto_log_atTop.comp hn)
  have h₁ : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)
  have h₂ : Tendsto (fun n : ℕ => ENNReal.ofReal (((log n)^3)⁻¹)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp ht)
  have hc := ENNReal.Tendsto.const_mul h₂ (Or.inr hf)
  rw [mul_zero] at hc
  have hd := ENNReal.Tendsto.mul hc (Or.inr (dyadPrice_ne_top (by positivity : 0 < β/2)))
    tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  have he := (tendsto_tsum_noiseCost waveFreq wave_ge wave_summable).add
    ((ENNReal.Tendsto.const_mul h₁ (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))).add hd)
  rw [zero_mul,mul_zero,zero_add,zero_add] at he
  exact he

end NonparametricBayes.HeavyTailedSeries

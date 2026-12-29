/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveFullSet

/-! # Uniform tail probabilities are measurable after completion
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. The supremum of the function error is
measurable on a common full set in coefficient space, even with
an arbitrary uncountable evaluation set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_waveData isMarkovKernel_dataLaw

variable {X : Type*} {ψ : Wave → X → ℝ} {C d : ℝ}

theorem measurableSet_setOf_regularWave_min_uniformBad (hψ : Localized ψ C) (hd : 0 < d)
    (g : Wave → ℝ) (r : ℝ) (m : ℕ) :
    MeasurableSet ({f | RegularWave f d m} ∩ uniformBad ψ g r) := by
  let S := {f | RegularWave f d m}
  have hs : MeasurableSet S := by
    simp only [S,RegularWave,Nat.cast_nonneg,true_and,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hc (z : X) : Continuous fun f : S => synthesize ψ f.val z := by
    have h (l) : Continuous (fun f : S => row ψ f.val z l) := by
      unfold row
      exact continuous_finsetSum _ fun k _ =>
        ((continuous_apply _).comp continuous_subtypeVal).mul continuous_const
    refine continuous_tsum h ((dyad_summable hd).mul_left (m*C)) fun l f => ?_
    have hp := zero_lt_one.trans_le (dyad_ge l)
    rw [Real.norm_eq_abs]
    refine (hψ.abs_row_le_sqrt_dyad (by positivity : 0 ≤ (m:ℝ)*(dyad l)^(-(1/2+d)))
      l (fun k => f.property.2 ⟨l,k⟩) z).trans_eq ?_
    have he : dyad l^(-(1/2+d))*√(dyad l) = dyad l^(-d) := by
      rw [sqrt_eq_rpow,← rpow_add hp];congr 1;ring
    rw [← he];ring
  have ho : IsOpen ((Subtype.val : S → Wave → ℝ) ⁻¹' uniformBad ψ g r) := by
    change IsOpen {f : S | ∃ z, r < |synthesize ψ f.val z - synthesize ψ g z|}
    rw [ofPred_exists]
    exact isOpen_iUnion fun z => isOpen_lt continuous_const ((hc z).sub continuous_const).abs
  rw [← Subtype.image_preimage_val]
  exact MeasurableSet.subtype_image hs ho.measurableSet

theorem measurableSet_regularSet_min_uniformBad (hψ : Localized ψ C) (hd : 0 < d)
    (g : Wave → ℝ) (r : ℝ) :
    MeasurableSet (regularSet d ∩ uniformBad ψ g r) := by
  rw [regularSet,ofPred_exists,iUnion_inter]
  exact MeasurableSet.iUnion (measurableSet_setOf_regularWave_min_uniformBad hψ hd g r)

theorem aemeasurable_measure_uniformBad {β q M : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]
    {s : ℕ → Wave → ℝ} {g : Wave → ℝ} (hψ : Localized ψ C)
    (hb : 0 < β) (hq : 1 ≤ q) (hg : RegularWave g β M)
    (hs : Fits waveFreq s (β+1/q)) (hm : moment H q ≠ ∞)
    {n : ℕ} {R : Kernel (Wave → ℝ) (Wave → ℝ)} [IsMarkovKernel R]
    (hr : IsPosterior (Measure.infinitePi (productPrior H (s n))) (waveData n) R) (r : ℝ) :
    AEMeasurable (fun y => R y (uniformBad ψ g r)) (waveData n g) := by
  have hu (i : Wave) : |(fun _ : Wave => √(n:ℝ)) i| ≤ √(n:ℝ) :=
    (abs_of_nonneg (sqrt_nonneg _)).le
  have hf : seriesPower 2 g ≠ ∞ := wave_decay_ne_top zero_lt_two
    (by linarith : 1 < (1/2+β)*2) hg.1 0 (fun i _ => hg.2 i)
  have he := ae_energy_ne_top (le_min hq (by norm_num)) (min_le_right _ _)
    (wave_power_ne_top hb hq hs n) (moment_ne_top (by positivity) (min_le_left _ _) hm) hu
  have ha : waveData n g ≪ waveData n ∘ₘ Measure.infinitePi (productPrior H (s n)) := by
    apply absolutelyContinuous_bind_of_mass
    intro hz
    obtain ⟨f,hf',hh⟩ := (he.and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
    exact hh (absolutelyContinuous_dataLaw _ hf' (energy_ne_top (by norm_num) le_rfl hf hu))
  have hz := hr.ae_null_set_eq_zero ha (measurableSet_regularSet (β/2)).compl
    (ae_iff.mp (ae_mem_regularSet hb hq hm hs n))
  refine (R.measurable_coe (measurableSet_regularSet_min_uniformBad hψ
    (by positivity : 0 < β/2) g r)).aemeasurable.congr ?_
  filter_upwards [hz] with y hy
  apply measure_congr
  filter_upwards [ae_iff.mpr (show R y {f | f ∉ regularSet (β/2)} = 0 from hy)] with f hf'
  simp [hf']

end NonparametricBayes.HeavyTailedSeries

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveCap

/-! # A block probability bound at the critical polynomial scale
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. Real absolute moments suffice.
A factor equal to the number of locations is absorbed before
summing over resolutions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw

/-- The points of absolute value greater than `v`. -/
def exceed (v : ℝ) := {x : ℝ | v < |x|}

theorem measurableSet_exceed (v : ℝ) : MeasurableSet (exceed v) :=
  measurableSet_lt measurable_const continuous_abs.measurable

theorem measure_scaleLaw_exceed_le (H : Measure ℝ) {q v : ℝ} (hq : 0 < q) (hv : 0 < v) (s : ℝ) :
    scaleLaw H s (exceed v) ≤ ENNReal.ofReal ((|s|/v)^q) * moment H q := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (|x|^q)) :=
    (continuous_abs.rpow_const fun _ => Or.inr hq.le).measurable.ennreal_ofReal
  refine (measure_mono (μ := scaleLaw H s) (show exceed v ⊆
    {x | ENNReal.ofReal (v^q) ≤ ENNReal.ofReal (|x|^q)} from fun _ h =>
    ENNReal.ofReal_le_ofReal (rpow_le_rpow hv.le (le_of_lt h) hq.le))).trans ?_
  refine (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).trans_eq ?_
  rw [scale_moment_eq H s hq.le,div_rpow (abs_nonneg _) hv.le,
    ENNReal.ofReal_div_of_pos (by positivity),div_eq_mul_inv,div_eq_mul_inv]
  ring

variable {β q L x b : ℝ} {s : Wave → ℝ}

theorem tsum_ite_mem_le_highFactor (H : Measure ℝ) (hq : 1 ≤ q) (hb : 0 < β) (hl : 1 ≤ L)
    (hx : 0 < x) (b : ℝ)
    (hs : ∀ i : Wave, x ≤ waveFreq i → |s i| ≤ waveFreq i ^ (-(1/2+(β+1/q)))) :
    (∑' i, if i ∈ heads (firstAbove x) then 0 else
      (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) *
        ∫⁻ f, (exceed (cap β L x (waveFreq i))).indicator (1 : ℝ → ℝ≥0∞) f ∂scaleLaw H (s i))) ≤
      highFactor H b q * ENNReal.ofReal ((L^3)⁻¹) * dyadPrice (β/2) := by
  simp_rw [lintegral_indicator_one (measurableSet_exceed _)]
  refine tsum_wave_le_dyadPrice (firstAbove x) _ (fun i hi => by rw [ite_eq_left hi]) ?_
  intro r k
  let j := firstAbove x
  let i : Wave := ⟨r+j,k⟩
  have hi :
      i ∉ heads (firstAbove x) := by rw [mem_heads_iff_fst_lt];exact not_lt.mpr
                                       (Nat.le_add_left _ _)
  have he : x ≤ waveFreq i :=
    (lt_dyad x).le.trans (dyad_mono (Nat.le_add_left _ _))
  have hu : dyad r ≤ waveFreq i/x := by
    rw [le_div_iff₀ hx]
    change _ ≤ dyad (r+j)
    rw [dyad_mul]
    exact mul_le_mul_of_nonneg_left (lt_dyad x).le (zero_le_one.trans (dyad_ge r))
  have hp := hx.trans_le he
  have ha := abs_div_cap_le hq hb hl hx he (dyad_ge r) hu (hs i he)
  rw [ite_eq_right hi]
  have ht := (measure_scaleLaw_exceed_le H (by linarith : 0 < q)
    (cap_pos (by linarith : 0 < L) hx hp β) (s i)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_rfl)
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl ht)).trans_eq ?_
  have hz : 0 < dyad r := zero_lt_one.trans_le (dyad_ge _)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (L^3)⁻¹*dyad r^(-(β/2))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (L^3)⁻¹)]
  unfold highFactor
  change _ = _ * ENNReal.ofReal ((waveFreq i)⁻¹)
  ring

end NonparametricBayes.HeavyTailedSeries

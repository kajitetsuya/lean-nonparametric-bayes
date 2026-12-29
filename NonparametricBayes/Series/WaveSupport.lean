/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.DyadicBudget

/-! # Support of wavelet coefficient laws with real moments
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10. A p-summable scale envelope implies
finite energy for p in [1,2]. For higher orders it suffices to
use the second moment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

theorem wave_decay_ne_top {a p D : ℝ} (hp : 0 < p) (ha : 1 < a*p) (hd : 0 ≤ D)
    {f : Wave → ℝ} (j : ℕ)
    (hf : ∀ i : Wave, j ≤ i.1 → |f i| ≤ D * (waveFreq i)^(-a)) :
    seriesPower p f ≠ ∞ := by
  let v := fun i => ENNReal.ofReal (|f i|^p)
  let u := fun i => if i ∈ heads j then v i else 0
  let w := fun i => if i ∈ heads j then 0 else v i
  have hu : (∑' i, u i) ≠ ∞ := by
    rw [tsum_eq_sum (s := heads j) fun i hi => by simp [u,hi]]
    exact ENNReal.sum_ne_top.mpr fun i hi => by simp [u,hi,v]
  have hw : (∑' i, w i) ≤ ENNReal.ofReal (D^p)*dyadPrice (a*p-1) := by
    refine tsum_wave_le_dyadPrice j w (fun i hi => by simp [w,hi]) ?_
    intro r k
    have hx : 0 < dyad (r+j) := zero_lt_one.trans_le (dyad_ge _)
    have hy : 0 < dyad r := zero_lt_one.trans_le (dyad_ge _)
    have hh := rpow_le_rpow (abs_nonneg _) (hf ⟨r+j,k⟩ (by simp)) hp.le
    rw [waveFreq,mul_rpow hd (by positivity),← rpow_mul hx.le] at hh
    have he : dyad (r+j)^(-a*p) ≤ dyad r^(-(a*p-1))*(dyad (r+j))⁻¹ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_nonpos hy (dyad_mono (Nat.le_add_right r j)) (by linarith : -(a*p-1) ≤ 0))
        (inv_nonneg.mpr hx.le))
      rw [← rpow_neg_one,← rpow_add hx];exact le_of_eq (by congr 1;ring)
    simp only [w,v,mem_heads_iff_fst_lt,not_lt.mpr (Nat.le_add_left j r),ite_false]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hh.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu,ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dyadPrice_ne_top (by linarith : 0 < a*p-1))) hw⟩) ?_
  rw [← tsum_add]
  exact tsum_le_tsum fun i => by by_cases h : i ∈ heads j <;> simp [u,w,v,h]

/-- The wavelet coefficients `g` lie in the Hölder-type ball of smoothness `β` and radius `M`. -/
def RegularWave (g : Wave → ℝ) (β M : ℝ) :=
  0 ≤ M ∧ ∀ i, |g i| ≤ M*(waveFreq i)^(-(1/2+β))

theorem RegularWave.wave_bounded_le {g : Wave → ℝ} {β M : ℝ} (h : RegularWave g β M) (hb : 0 < β)
    (i : Wave) : |g i| ≤ M :=
  (h.2 _).trans (mul_le_of_le_one_right h.1
    (rpow_le_one_of_one_le_of_nonpos (wave_ge _) (by linarith)))

theorem wave_power_ne_top {β q : ℝ} (hb : 0 < β) (hq : 1 ≤ q) {s : ℕ → Wave → ℝ}
    (hs : Fits waveFreq s (β+1/q)) (n) :
    seriesPower (min q 2) (s n) ≠ ∞ := by
  obtain ⟨B,h⟩ := hs.2
  have hh : 1 < (1/2+(β+1/q))*min q 2 := by
    have hp : 0 < q := by linarith
    rcases le_total q 2 with he|he
    · rw [min_eq_left he,add_mul,add_mul,one_div q,inv_mul_cancel₀ hp.ne']
      nlinarith
    rw [min_eq_right he];linarith [one_div_pos.mpr hp]
  refine wave_decay_ne_top (by positivity) hh zero_le_one (firstAbove B) fun i hi => ?_
  rw [one_mul]
  exact h n i ((lt_dyad B).le.trans (dyad_mono hi))

end NonparametricBayes.HeavyTailedSeries

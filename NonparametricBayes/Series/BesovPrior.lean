/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovLoss
public import NonparametricBayes.Series.TailPrices

/-! # Oversmoothed scales on the complete wavelet index set
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Equations (13), (18), and (23), PDF pp. 9–11. A separate
coefficient at level −1 has multiplier 1/2. Its inclusion also
accounts for the last scaling coefficient of a regrouped basis.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries
open scoped Topology

abbrev Index := Option Wave

def frequency (i : Index) := i.elim 1 waveFreq
/-- The prior scales: `1/2` for the separate coefficient, and oversmoothed scales in the frequency
of each wavelet. -/
def scale (i : Index) := i.elim (1/2) (fun j => overScale (log 2)⁻¹ (waveFreq j))
def asWave : Wave ↪ Index := ⟨some,fun _ _ h => Option.some.inj h⟩
def lowSet (x : ℝ) := insert none ((heads (firstAbove x)).map asWave)
def highSet (x : ℝ) := {i | x < frequency i}

theorem scale_eq (l : ℕ) (i : Fin (2^l)) :
    scale (some ⟨l,i⟩) = (2:ℝ)^(-((l:ℝ)^2)) := overScale_eq_two_rpow _

theorem freq_ge (i : Index) : 1 ≤ frequency i := by
  cases i with
  | none => exact le_rfl
  | some j => exact wave_ge j

theorem low_iff {x : ℝ} (hx : 1 ≤ x) (i : Index) : i ∈ lowSet x ↔ frequency i ≤ x := by
  cases i with
  | none => simp [lowSet,frequency,hx,asWave]
  | some j =>
    have h : j.1 < firstAbove x ↔ waveFreq j ≤ x := by
      refine ⟨dyad_le,fun hu => ?_⟩
      by_contra! he
      exact (lt_dyad x).not_ge ((dyad_mono he).trans hu)
    change some j ∈ lowSet x ↔ waveFreq j ≤ x
    rw [lowSet,Finset.mem_insert,Finset.mem_map,← h]
    constructor
    · rintro (he|⟨k,hk,he⟩)
      · cases he
      have hh : k = j := Option.some.inj he
      exact hh ▸ (mem_heads_iff_fst_lt _ _).mp hk
    exact fun hj => .inr ⟨j,(mem_heads_iff_fst_lt _ _).mpr hj,rfl⟩

theorem card_lowSet_le_two_mul {x : ℝ} (hx : 1 ≤ x) : ((lowSet x).card:ℝ) ≤ 2*x := by
  have he : (lowSet x).card = 2^firstAbove x := by
    rw [lowSet,Finset.card_insert_of_notMem (by simp [asWave]),Finset.card_map,heads_card]
  rw [he,Nat.cast_pow,Nat.cast_ofNat]
  exact dyad_le_two_mul hx

theorem prices_summable : Summable fun i => weakPrice 1 (frequency i) := by
  let F := fun i => ENNReal.ofReal (weakPrice 1 (frequency i))
  let G := fun i => if i = (none : Index) then F i else 0
  let D := fun i => if i = (none : Index) then 0 else F i
  have hG : (∑' i, G i) ≠ ∞ := by
    rw [tsum_eq_single none (fun i hi => by simp [G,hi])]
    simp [G,F]
  have hD : (∑' i, D i) ≠ ∞ := by
    have he : Function.support D ⊆ range (some : Wave → Index) := by
      rintro (_|i) hi
      · exact (hi (by simp [D])).elim
      exact ⟨i,rfl⟩
    rw [← (show Function.Injective (some : Wave → Index) from fun _ _ h => Option.some.inj h).tsum_eq he]
    simpa [D,F,frequency,weakPrice,show -(1+1:ℝ) = -2 by norm_num,
      rpow_neg (zero_le_one.trans (wave_ge _)),rpow_two] using wave_summable.tsum_ofReal_ne_top
  have hu : (∑' i, F i) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hG,hD⟩) ?_
    rw [← tsum_add]
    exact tsum_le_tsum fun i => by cases i <;> simp [D,G]
  have hf (i) : 0 ≤ weakPrice 1 (frequency i) := rpow_nonneg (zero_le_one.trans (freq_ge i)) _
  simpa only [F,ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal hu

theorem scale_floor {x : ℝ} (hl : 1 ≤ log x) (i : Index) (hi : frequency i ≤ x) :
    exp (-((log 2)⁻¹*(log x)^2)) ≤ |scale i| ∧ |scale i| ≤ 1 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  cases i with
  | none =>
    change exp _ ≤ |(1:ℝ)/2| ∧ |(1:ℝ)/2| ≤ 1
    rw [abs_of_pos (by norm_num),exp_neg,one_div]
    refine ⟨(inv_le_inv₀ (exp_pos _) (by norm_num)).mpr ?_,by norm_num⟩
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 2),← div_eq_inv_mul,le_div_iff₀ hp]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  | some j =>
    have he := log_le_log (zero_lt_one.trans_le (wave_ge j)) hi
    change exp _ ≤ |exp _| ∧ |exp _| ≤ 1
    rw [abs_of_pos (exp_pos _)]
    exact ⟨exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg (wave_ge j)) he 2) (by positivity))),
      exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

theorem eventually_abs_scale_le_frequency_rpow (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ i, x < frequency i → |scale i| ≤ frequency i^(-B) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop (B*log 2))] with x hx hl
  rintro (_|i) hi
  · exact (not_lt_of_ge hx hi).elim
  change x < waveFreq i at hi
  have hp := zero_lt_one.trans_le hx
  have hu := hl.trans (log_le_log hp hi.le)
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  change |overScale _ (waveFreq i)| ≤ (waveFreq i)^(-B)
  rw [overScale,abs_of_pos (exp_pos _),rpow_def_of_pos (hp.trans hi),exp_le_exp,
    ← div_eq_inv_mul]
  rw [mul_neg,neg_le_neg_iff,le_div_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_right hu (log_nonneg (wave_ge i))]

end NonparametricBayes.BesovSeries

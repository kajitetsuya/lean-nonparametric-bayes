/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.InverseWindow
public import NonparametricBayes.Series.PowerTailSum
public import NonparametricBayes.Series.SobolevContraction

/-! # Variance and bias beyond the inverse cut
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–2, PDF pp. 7–9. The cut is rounded upwards.
The envelope high cost is bounded by the Sobolev energy of the
truth, while the tail variance is bounded without truncation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

/-- The frequency `i + 1` of the coordinate `i`. -/
def freq (i : ℕ) : ℝ := (i:ℝ)+1

theorem freq_ge (i : ℕ) : 1 ≤ freq i := by simp [freq]

theorem freq_sq_summable : Summable (fun i => ((freq i)^2)⁻¹) := by
  have h := (summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)
  simpa [freq,Function.comp_def] using h

variable {β ν c C R : ℝ} {n : ℕ} {κ : ℕ → ℝ}

theorem effective_le_freq {i : ℕ} (hi : i ≥ cutoff β ν n) :
    effective β ν n ≤ freq i :=
  (Nat.le_ceil (effective β ν n)).trans ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))

theorem cut_low_le (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n) {i : ℕ} (hi : i < cutoff β ν n) :
    freq i ≤ n ∧ freq i ≤ 2*effective β ν n := by
  obtain ⟨_,hu,_,he⟩ := cutoff_bounds hb hv hn
  have hh : freq i ≤ (cutoff β ν n : ℝ) := by
    simpa [freq] using (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ cutoff β ν n from hi)
  exact ⟨hh.trans (Nat.cast_le.mpr hu),hh.trans he⟩

theorem high_prior_energy_le (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n)
    {s : ℕ → ℝ} (hs : ∀ i ≥ cutoff β ν n, |s i| ≤ freq i ^ (-(1/2+β))) :
    highEnergy (Finset.range (cutoff β ν n)) s ≤
      ENNReal.ofReal ((baseRate β ν n)^2/(2*β)) := by
  obtain ⟨hj,_,hl,_⟩ := cutoff_bounds hb hv hn
  refine (high_energy_decay_le hb hj hs).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ (by positivity)))
  have hx : 0 < effective β ν n := by unfold effective;positivity
  rw [base_eq (by positivity : 0 < (n:ℝ)),← rpow_mul_natCast hx.le]
  push_cast
  rw [show -β*2 = -(2*β) by ring]
  exact rpow_le_rpow_of_nonpos hx hl (by linarith)

theorem high_bias_le (hb : 0 < β) (hv : 0 ≤ ν) (hn : 0 < n) (hl : 1 ≤ log n)
    (i : ℕ) (hi : i ≥ cutoff β ν n) (g : ℝ) :
    34*noiseLevel n (freq i)^4*g^2 ≤
      (34*((2+(β/4)⁻¹)*log n)^4*baseRate β ν n ^ 2)*(frequencyWeight β i*g^2) := by
  have hx : 0 < effective β ν n := by unfold effective;positivity
  have he := (effective_bounds hb hv (by exact_mod_cast show 1 ≤ n from hn : 1 ≤ (n:ℝ))).2
  have hk := effective_le_freq hi
  have hu := high_noise_le hl hx he hk (by positivity : 0 < β/4)
  have hz : 0 ≤ noiseLevel n (freq i) := add_nonneg (by linarith) (log_nonneg (freq_ge _))
  have hq : ((freq i/effective β ν n)^(β/4))^4 ≤ baseRate β ν n ^ 2 * frequencyWeight β i := by
    have hf : 0 < freq i := hx.trans_le hk
    have hs : 1 ≤ freq i/effective β ν n := (one_le_div hx).mpr hk
    rw [← rpow_mul_natCast (by positivity)]
    refine (rpow_le_rpow_of_exponent_le hs (by push_cast;linarith :
      β/4*((4:ℕ):ℝ) ≤ 2*β)).trans_eq ?_
    rw [div_rpow hf.le hx.le,base_eq (by positivity : 0 < (n:ℝ)),← rpow_mul_natCast hx.le]
    push_cast
    rw [show -β*2 = -(2*β) by ring,rpow_neg hx.le,div_eq_inv_mul]
    rfl
  have h := pow_le_pow_left₀ hz hu 4
  rw [mul_pow] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 34))
    (sq_nonneg g)).trans_eq (by ring)

end NonparametricBayes.HeavyTailedSeries

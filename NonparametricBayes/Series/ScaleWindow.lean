/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LocalLogPrice

/-! # Oversmoothing and polynomial coefficient scales
Agapiou and Castillo, arXiv:2308.04916v3, Equations (5) and (6), PDF p. 4. A low frequency log-square
floor and an eventual high frequency power envelope are enough.
Deletion or extra shrinkage above the sample size is harmless.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

variable {I : Type*}

/-- The scales are at most one and not too small at low frequencies, and at high frequencies they
decay at least as fast as smoothness `α` requires. -/
def Fits (k : I → ℝ) (s : ℕ → I → ℝ) (α : ℝ) : Prop :=
  (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ i, k i ≤ n →
    exp (-(D*(log n)^2)) ≤ |s n i| ∧ |s n i| ≤ 1) ∧
  ∃ B : ℝ, ∀ n i, B ≤ k i → |s n i| ≤ k i ^ (-(1/2+α))

def overScale (c x : ℝ) := exp (-(c*(log x)^2))

def powerScale (α x : ℝ) := x ^ (-(1/2+α))

def truncate (k : I → ℝ) (s : ℕ → I → ℝ) (n : ℕ) (i : I) :=
  if k i ≤ n then s n i else 0

theorem Fits.truncate {k : I → ℝ} {s : ℕ → I → ℝ} {α : ℝ} (h : Fits k s α) :
    Fits k (HeavyTailedSeries.truncate k s) α := by
  obtain ⟨⟨D,hd,hl⟩,B,hb⟩ := h
  refine ⟨⟨D,hd,?_⟩,B,fun n i hi => ?_⟩
  · filter_upwards [hl] with n hn
    intro i hu
    simpa [HeavyTailedSeries.truncate,hu] using hn i hu
  unfold HeavyTailedSeries.truncate
  split
  · exact hb n i hi
  rw [abs_zero]
  exact (abs_nonneg _).trans (hb n i hi)

theorem over_fits {k : I → ℝ} (hk : ∀ i, 1 ≤ k i) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Fits k (fun _ i => overScale c (k i)) α := by
  refine ⟨⟨c,hc.le,.of_forall fun n i hi => ?_⟩,exp ((1/2+α)/c),fun _ i hi => ?_⟩
  · have he := log_le_log (by linarith [hk i] : 0 < k i) hi
    simp only [overScale,abs_of_pos (exp_pos _)]
    exact ⟨exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg (hk i)) he 2) hc.le)),
      exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  have he := (div_le_iff₀ hc).mp (le_log_iff_exp_le (by linarith [hk i] : 0 < k i) |>.mpr hi)
  simp only [overScale,abs_of_pos (exp_pos _)]
  rw [rpow_def_of_pos (by linarith [hk i] : 0 < k i),exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right he (log_nonneg (hk i))]

theorem power_fits {k : I → ℝ} (hk : ∀ i, 1 ≤ k i) {α β : ℝ}
    (hb : 0 ≤ β) (ha : β ≤ α) :
    Fits k (fun _ i => powerScale α (k i)) β := by
  have hp : 0 < 1/2+α := by linarith
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨⟨1/2+α,hp.le,?_⟩,1,fun _ i hi => ?_⟩
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    intro i hi
    have hx : 0 < k i := by linarith [hk i]
    have hh := log_le_log hx hi
    rw [powerScale,abs_of_pos (by positivity),rpow_def_of_pos hx]
    constructor
    · rw [exp_le_exp]
      have hz : log (k i) ≤ (log n)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hz hp.le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (log_nonneg (hk i)) (neg_nonpos.mpr hp.le))
  have hx : 0 < k i := by linarith
  simp only [powerScale,abs_of_pos (rpow_pos_of_pos hx _)]
  exact rpow_le_rpow_of_exponent_le hi (by linarith)

theorem overScale_eq_two_rpow (l : ℕ) :
    overScale (log 2)⁻¹ ((2:ℝ)^l) = (2:ℝ)^(-((l:ℝ)^2)) := by
  rw [overScale,log_pow,rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  congr 1
  field_simp

end NonparametricBayes.HeavyTailedSeries

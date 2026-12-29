/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovElbow
public import NonparametricBayes.Series.WaveSupport

/-! # Coefficient envelopes and the fine index
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, equations (12)–(14), PDF pp. 9–11. Any
summable fine index implies the same single-level budget.
The supremum fine index is the primitive hypothesis.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries

/-- Wavelet coefficients, with one separate coefficient at `none`. -/
abbrev Coeff := Option Wave → ℝ

def block (f : Coeff) (l : ℕ) (i : Fin (2^l)) := f (some ⟨l,i⟩)

/-- The coefficients `g` lie in the Besov-type ball of radius `M` with smoothness `s`, index `p`,
and supremum over levels. -/
def Envelope (s p M : ℝ) (g : Coeff) :=
  0 ≤ M ∧ |g none| ≤ M ∧ ∀ l, BlockBound p (block g l) (M*dyad l^(-decay s p))

/-- The coefficients `g` lie in the Hölder-type ball of radius `M` and smoothness `s`. -/
def SupEnvelope (s M : ℝ) (g : Coeff) :=
  0 ≤ M ∧ |g none| ≤ M ∧ ∀ l i, |block g l i| ≤ M*dyad l^(-(s+1/2))

def blockSize (p : ℝ) (g : Coeff) (l : ℕ) := (∑ i, |block g l i|^p)^(1/p)

variable {s p P q M : ℝ} {g : Coeff}

theorem envelope_of_series (hp : 0 < p) (hq : 0 < q) (hm : 0 ≤ M) (h₀ : |g none| ≤ M)
    (hs : (∑' l, ENNReal.ofReal ((dyad l^decay s p * blockSize p g l)^q)) ≤ ENNReal.ofReal (M^q)) :
    Envelope s p M g := by
  refine ⟨hm,h₀,fun l => ?_⟩
  have hl := zero_lt_one.trans_le (dyad_ge l)
  have he := (le_tsum (f := fun l =>
    ENNReal.ofReal ((dyad l^decay s p * blockSize p g l)^q)) l).trans hs
  have hb : 0 ≤ blockSize p g l := by unfold blockSize;positivity
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity),
    rpow_le_rpow_iff (by positivity) hm hq] at he
  unfold BlockBound
  rw [rpow_neg hl.le,← div_eq_mul_inv]
  have hu : blockSize p g l ≤ M/(dyad l)^decay s p := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he
  have h := rpow_le_rpow hb hu hp.le
  unfold blockSize at h
  rwa [← rpow_mul (by positivity),one_div_mul_cancel hp.ne',rpow_one] at h

theorem Envelope.reduce (h : Envelope s p M g) (hp : 0 < P) (hl : P ≤ p) :
    Envelope s P M g := by
  refine ⟨h.1,h.2.1,fun l => ?_⟩
  have hm := h.1
  have hx := zero_lt_one.trans_le (dyad_ge l)
  have he : (Fintype.card (Fin (2^l)):ℝ) = dyad l := by simp [dyad]
  have hh := (h.2.2 l).weaker (by positivity) hp hl (by rw [he];exact hx)
  rw [he,mul_left_comm,← rpow_add hx,show 1/P-1/p + -decay s p = -decay s P by
    unfold decay; ring] at hh
  exact hh

theorem SupEnvelope.envelope_reduce (h : SupEnvelope s M g) (hp : 0 < P) : Envelope s P M g := by
  refine ⟨h.1,h.2.1,fun l => ?_⟩
  have hm := h.1
  have hx := zero_lt_one.trans_le (dyad_ge l)
  have hh := blockBound_card_rpow_mul hp (by positivity) (h.2.2 l)
  rw [show (Fintype.card (Fin (2^l)):ℝ) = dyad l by simp [dyad],mul_left_comm,
    ← rpow_add hx,show 1/P + -(s+1/2) = -decay s P by unfold decay;ring] at hh
  exact hh

theorem Envelope.abs_block_le_dyad (h : Envelope s p M g) (hp : 1 ≤ p) (hs : 0 < s)
    (l : ℕ) (i : Fin (2^l)) : |block g l i| ≤ M*dyad l := by
  have hx := zero_lt_one.trans_le (dyad_ge l)
  have hm := h.1
  refine ((h.2.2 l).point_le (by positivity) (by linarith) i).trans
    (mul_le_mul_of_nonneg_left ?_ hm)
  have hh : 1/p ≤ 1 := (div_le_one (by linarith)).mpr hp
  simpa using rpow_le_rpow_of_exponent_le (dyad_ge l)
    (by unfold decay;linarith : -decay s p ≤ 1)

end NonparametricBayes.BesovSeries

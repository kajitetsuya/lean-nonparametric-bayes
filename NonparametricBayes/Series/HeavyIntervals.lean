/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.PriorSplit

/-! # Lower mass from a logarithmic density envelope
Agapiou and Castillo, arXiv:2308.04916v3, Equations (7)–(8), PDF p. 4. The primitive condition only
lower bounds mass on intervals. Neither an upper density bound
nor monotonicity of the density is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

/-- The price `C * (1 + log (1 + x) ^ p)`. -/
def logPrice (C p x : ℝ) := C*(1+log (1+x)^p)

/-- An interval of length `w` starting at `x` has `H`-mass at least `w * exp (-logPrice C p B)`
whenever `|x| + w ≤ B`. -/
def IntervalFloor (H : Measure ℝ) (C p : ℝ) :=
  ∀ (x w B : ℝ), 0 < w → |x|+w ≤ B →
    ENNReal.ofReal (exp (-logPrice C p B)*w) ≤ H (Icc x (x+w))

variable {H : Measure ℝ} {C p t g s a b u r : ℝ}

theorem intervalFloor_density {h : ℝ → ℝ}
    (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x)))
    (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hl : ∀ x, exp (-logPrice C p |x|) ≤ h x) :
    IntervalFloor H C p := by
  intro x w B hw hb
  rw [hh,withDensity_apply _ measurableSet_Icc,ENNReal.ofReal_mul (exp_pos _).le,
    ← show volume (Icc x (x+w)) = ENNReal.ofReal w by rw [Real.volume_Icc,add_sub_cancel_left],
    ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun z hz =>
    ENNReal.ofReal_le_ofReal ((exp_le_exp.mpr (neg_le_neg ?_)).trans (hl z))
  have he : |z| ≤ B := by
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2,le_abs_self x,neg_le_abs x]
  unfold logPrice
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (rpow_le_rpow
    (log_nonneg (by simp)) (log_le_log (by positivity) (by linarith)) hp)) hc

theorem intervalFloor_log_density {h : ℝ → ℝ}
    (hh : H = volume.withDensity (fun x => ENNReal.ofReal (h x)))
    (hc : 0 ≤ C) (hp : 0 ≤ p) (hs : ∀ x, h |x| = h x)
    (hl : ∀ x, 0 ≤ x → 0 < h x ∧ log (1/h x) ≤ logPrice C p x) :
    IntervalFloor H C p := by
  refine intervalFloor_density hh hc hp fun x => ?_
  obtain ⟨he,hb⟩ := hl |x| (abs_nonneg _)
  rw [one_div,log_inv] at hb
  rw [← hs x,← exp_log he]
  exact exp_le_exp.mpr (by linarith)

theorem IntervalFloor.reserve_pos (hf : IntervalFloor H C p) (b : ℝ) :
    0 < HeavyTailedSeries.reserve H b := by
  have hh (x : ℝ) : 0 < H (Icc x (x+1)) :=
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hf x 1 (|x|+1) zero_lt_one le_rfl)
  exact HeavyTailedSeries.reserve_pos (by simpa using hh 0) (by simpa using hh (-1)) b

theorem IntervalFloor.resolves (hf : IntervalFloor H C p) (hs : s ≠ 0)
    {B l : ℝ} (hb : |g/s|+exp (-l) ≤ B) (hw : |t*s| *exp (-l) ≤ b)
    (hr : 2*a ≤ r) (he : (a+b)^2/2+(logPrice C p B+l)+u ≤ r^2/8) :
    Resolves H t s g a r u := by
  refine ⟨hr,b,logPrice C p B+l,Icc (g/s) (g/s+exp (-l)),he,?_,?_⟩
  · rw [neg_add,exp_add]
    exact hf _ _ _ (exp_pos _) hb
  intro f h
  have hx : |f-g/s| ≤ exp (-l) := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2]
  have hq : t*(s*f-g) = t*s*(f-g/s) := by field_simp
  rw [hq,abs_mul]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hw

end NonparametricBayes.HeavyTailedSeries

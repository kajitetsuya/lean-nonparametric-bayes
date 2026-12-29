/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.JumpMoments
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The factors of the posterior density in the proportional hazard model
GV (2017), Theorem 13.36, p. 427. At a failure time, the jump of the cumulative hazard function has a posterior density proportional to s⁻¹q(s)(1-(1-s)^w)(1-s)^(R-w), where w is the relative risk of the failure and R is the sum of the relative risks of the observations at risk. The results of `HazardMoments` apply to the function q(s)(1-(1-s)^w)/s, which is close to w q₀ near zero.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxFactors
open HazardMoments hiding moment

/-- The probability of a failure at a jump s with the relative risk w, divided by s. -/
def ratio (w s : ℝ) : ℝ := (1-(1-s)^w)/s

theorem ratio_nonneg {w s : ℝ} (hw : 0 ≤ w) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ ratio w s :=
  div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hw)) hs.1.le

theorem ratio_pos {w s : ℝ} (hw : 0 < w) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < ratio w s :=
  div_pos (sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hw)) hs.1

theorem ratio_le {w s : ℝ} (hw : 0 ≤ w) (hs : s ∈ Ioo (0 : ℝ) 1) : ratio w s ≤ 1+w := by
  have p := sub_pos.mpr hs.2
  rw [ratio,div_le_iff₀ hs.1]
  have h := one_add_mul_self_le_rpow_one_add (s := -s) (by linarith [hs.2]) (p := 1+w) (by linarith)
  rw [← sub_eq_add_neg] at h
  have h₁ : (1-s)^(1+w) ≤ (1-s)^w := Real.rpow_le_rpow_of_exponent_ge p (by linarith [hs.1]) (by linarith)
  linarith

/-- Near zero, the ratio is close to w. -/
theorem abs_ratio_sub_le {w s : ℝ} (hw : 0 < w) (hs : s ∈ Ioo (0 : ℝ) 1) : |ratio w s-w| ≤
    w*(1+w)*(s*(1-s)⁻¹) := by
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) s) : HasDerivAt (fun s => 1-(1-s)^w) (w*(1-z)^(w-1)) z := by
    have p : 1-z ≠ 0 := by linarith [hz.2,hs.2]
    have h := (((hasDerivAt_id z).const_sub 1).rpow_const (p := w) (Or.inl p)).const_sub 1
    refine h.congr_deriv ?_
    simp only [id]
    ring
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (fun s => 1-(1-s)^w) (fun z => w*(1-z)^(w-1)) hs.1 (fun z hz => (hd z hz).continuousAt.continuousWithinAt) fun z hz => hd z ⟨hz.1.le,hz.2.le⟩
  have h₁ : ratio w s = w*(1-z)^(w-1) := by
    rw [h]
    simp only [sub_zero,Real.one_rpow,sub_self,ratio]
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1,hz.2.trans hs.2⟩
  have p₁ := sub_pos.mpr hz'.2
  have p₂ := sub_pos.mpr hs.2
  rw [h₁,show w*(1-z)^(w-1)-w = w*((1-z)^(w-1)-1) by ring,abs_mul,abs_of_pos hw,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  have h₂ : 1 ≤ (1-z)⁻¹ := (one_le_inv₀ p₁).mpr (by linarith [hz.1])
  have h₃ : (1-z)^(w-1) ≤ (1-z)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge p₁ (by linarith [hz.1]) (by linarith)
  have h₄ : (1-z)⁻¹-1 = z*(1-z)⁻¹ := by field_simp; ring
  have h₅ : 1-(1+w)*z ≤ (1-z)^(w-1) := by
    have h₆ : (1-z)^(1+w) ≤ (1-z)^(w-1) := Real.rpow_le_rpow_of_exponent_ge p₁ (by linarith [hz.1]) (by linarith)
    have h₇ := one_add_mul_self_le_rpow_one_add (s := -z) (by linarith [hz'.2]) (p := 1+w) (by linarith)
    rw [← sub_eq_add_neg] at h₇
    linarith
  have h₆ : z*(1-z)⁻¹ ≤ s*(1-s)⁻¹ := mul_le_mul hz.2.le (inv_anti₀ p₂ (by linarith [hz.2])) (inv_nonneg.mpr p₁.le) hs.1.le
  have h₇ : z ≤ z*(1-z)⁻¹ := le_mul_of_one_le_right hz.1.le h₂
  have h₈ : 0 ≤ w*(z*(1-z)⁻¹) := mul_nonneg hw.le (mul_nonneg hz.1.le (inv_nonneg.mpr p₁.le))
  have h₉ : (1+w)*(z*(1-z)⁻¹) ≤ (1+w)*(s*(1-s)⁻¹) := mul_le_mul_of_nonneg_left h₆ (by linarith)
  have h₁₀ : (1+w)*z ≤ (1+w)*(z*(1-z)⁻¹) := mul_le_mul_of_nonneg_left h₇ (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- The function q for a jump at a failure with the relative risk w. -/
def failed (q : ℝ → ℝ) (w s : ℝ) : ℝ := ratio w s*q s

theorem measurable_failed {q : ℝ → ℝ} (hq : Measurable q) (w : ℝ) : Measurable (failed q w) :=
  ((measurable_const.sub ((measurable_const.sub measurable_id).pow_const w)).div measurable_id).mul hq

/-- The function for a failure satisfies the same condition as q, uniformly over bounded relative risks. -/
theorem failed_near {q : ℝ → ℝ} {q₀ A C α κ W w : ℝ} (h : Near q q₀ C α κ) (hq₀ : |q₀| ≤ A) (hC : 0 ≤ C) (hα : α ≤ 1) (hκ : 0 ≤ κ) (hw : 0 < w) (hW : w ≤ W) :
    Near (failed q w) (w*q₀) ((1+W)*C+A*(W*(1+W))) α (κ+1) := by
  refine ⟨measurable_failed h.measurable w,fun s hs => ?_⟩
  have p := sub_pos.mpr hs.2
  have hW₀ := hw.trans_le hW
  have hA : 0 ≤ A := (abs_nonneg _).trans hq₀
  have e₁ : (1-s)^(-(κ+1)) = (1-s)^(-κ)*(1-s)⁻¹ := by rw [neg_add,Real.rpow_add p,Real.rpow_neg_one]
  have e₂ : 1 ≤ (1-s)⁻¹ := (one_le_inv₀ p).mpr (by linarith [hs.1])
  have e₃ : 1 ≤ (1-s)^(-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos p (by linarith [hs.1]) (by linarith)
  have e₄ : s ≤ s^α := by
    have := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hα
    rwa [Real.rpow_one] at this
  have hs₀ : 0 ≤ s^α := Real.rpow_nonneg hs.1.le _
  have h₁ : |ratio w s*(q s-q₀)| ≤ (1+W)*(C*s^α*((1-s)^(-κ)*(1-s)⁻¹)) := by
    rw [abs_mul,abs_of_nonneg (ratio_nonneg hw.le hs)]
    refine mul_le_mul ((ratio_le hw.le hs).trans (by linarith)) ((h.bound s hs).trans ?_) (abs_nonneg _) (by linarith)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) e₂) (mul_nonneg hC hs₀)
  have h₂ : |q₀*(ratio w s-w)| ≤ A*(W*(1+W)*(s^α*((1-s)^(-κ)*(1-s)⁻¹))) := by
    rw [abs_mul]
    refine mul_le_mul hq₀ ((abs_ratio_sub_le hw hs).trans ?_) (abs_nonneg _) hA
    refine mul_le_mul (mul_le_mul hW (by linarith) (by linarith) hW₀.le) (mul_le_mul e₄ (le_mul_of_one_le_left (by linarith) e₃) (by linarith) hs₀) (mul_nonneg hs.1.le (by linarith)) (by positivity)
  rw [failed,show ratio w s*q s-w*q₀ = ratio w s*(q s-q₀)+q₀*(ratio w s-w) by ring,e₁]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end NonparametricBayes.CoxFactors
end

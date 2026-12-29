/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A bounded discrepancy for hierarchical comparisons
GV (2017), Theorem 7.16, pp. 175–176. The function p²/(p+q)
is a nonnegative part of triangular discrimination. Its one-step
increment is controlled by the first law alone. This local
calculation does not use Gaussian tail estimates on log splits.
-/
@[expose] public section
noncomputable section
open Set
namespace NonparametricBayes

def squareShare (p q : ℝ) := p^2/(p+q)

def splitGap (t u : ℝ) := (t-u)^2/(t+u)

theorem squareShare_mem_Icc_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    squareShare p q ∈ Icc (0:ℝ) p := by
  refine ⟨by unfold squareShare;positivity,?_⟩
  rcases hp.eq_or_lt with h|h
  · simp [squareShare,← h]
  unfold squareShare
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem splitGap_mem_Icc_zero {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    splitGap t u ∈ Icc (0:ℝ) |t-u| := by
  refine ⟨by unfold splitGap;positivity,?_⟩
  by_cases h : t+u = 0
  · simp [splitGap,h]
  have hh : |t-u| ≤ t+u := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold splitGap
  apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
  simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_left hh (abs_nonneg (t-u))

theorem squareShare_le_two {p q t u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let a := p/(p+q)
    squareShare (p*t) (q*u) ≤ 2*a*(p*t) - a^2*(p*t+q*u) + p*splitGap t u := by
  intro a
  have hs := (splitGap_mem_Icc_zero ht hu).1
  by_cases h : p*t+q*u = 0
  · have hx : p*t = 0 := by nlinarith
    unfold squareShare
    rw [h,hx]
    simp only [div_zero,mul_zero,sub_zero,zero_add]
    exact mul_nonneg hp hs
  have h0 := lt_of_le_of_ne (show 0 ≤ p*t+q*u by positivity) (Ne.symm h)
  have h1 : 0 < p+q := by by_contra! hn;apply h;rw [show p = 0 by linarith,show q = 0 by linarith];ring
  have h2 : 0 < t+u := by by_contra! hn;apply h;rw [show t = 0 by linarith,show u = 0 by linarith];ring
  have hv : (p*q)^2 / ((p+q)^2*(p*t+q*u)) ≤ p/(t+u) := by
    rw [div_le_div_iff₀ (by positivity) h2]
    have he : p*q^2*(t+u) ≤ (p+q)^2*(p*t+q*u) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he hp)
  calc
    _ = 2*a*(p*t) - a^2*(p*t+q*u) +
        (p*q)^2 / ((p+q)^2*(p*t+q*u)) * (t-u)^2 := by
      unfold a squareShare
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans_eq (by unfold splitGap;ring)

theorem squareShare_binary_le {p q t u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    squareShare (p*t) (q*u) + squareShare (p*(1-t)) (q*(1-u)) ≤
      squareShare p q + p*(splitGap t u + splitGap (1-t) (1-u)) := by
  apply (add_le_add (squareShare_le_two hp hq ht.1 hu.1)
    (squareShare_le_two hp hq (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2))).trans_eq
  by_cases h : p+q = 0
  · rw [show p = 0 by linarith,show q = 0 by linarith]
    simp [squareShare]
  unfold squareShare
  field_simp
  ring

theorem splitGap_midpoint_le {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    splitGap t u ≤ 4*(t-1/2)^2 + 4*(t-u)^2 := by
  by_cases h : t+u < 1/4
  · have hv :=
      (splitGap_mem_Icc_zero ht hu).2.trans
        (show |t-u| ≤ t+u from abs_le.mpr ⟨by linarith,by linarith⟩)
    nlinarith [sq_nonneg (t-u)]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  unfold splitGap
  rw [div_le_iff₀ (by linarith : 0 < t+u)]
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) (sq_nonneg (t-u))]

end NonparametricBayes

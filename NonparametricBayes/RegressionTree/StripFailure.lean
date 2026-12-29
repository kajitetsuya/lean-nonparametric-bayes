/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.StripGrid

/-! # Continuous functions that cross many unmatched pieces
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(iv)–(v), PDF p. 21. The exponents are both one
quarter, so the tie rule splits coordinate one at the first step.
Use a horizontal midpoint and vertical cuts from stripCuts.
At v=2 the numerical boundary condition holds with equality.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open scoped Topology

def stripWidth (n : ℕ) := ((n:ℝ)^12)⁻¹
def period (n : ℕ) := ((n:ℝ)^8)⁻¹
def slope (n : ℕ) := (n:ℝ)^9
def cuts (n : ℕ) := stripCuts (n^8) (n^4) (period n) (stripWidth n)
def ramp (n : ℕ) (x y : ℝ) := x+slope n*y

variable {n : ℕ}

theorem strip_parameters (hn : 0 < n) :
    (↑(n^8 : ℕ):ℝ) * period n = 1 ∧
    (↑(n^4 : ℕ):ℝ) * stripWidth n = period n ∧
    (slope n)^4*(stripWidth n)^3 = 1 ∧
    period n^(1+(2:ℝ)*(1/4)) = stripWidth n ∧ period n^(1/4:ℝ) ≤ 1 := by
  have hp : 0 < (n:ℝ) := by positivity
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  unfold period slope stripWidth
  push_cast
  refine ⟨mul_inv_cancel₀ (by positivity),?_,?_,?_,?_⟩
  · field_simp
  · field_simp
  · rw [inv_rpow (by positivity),← rpow_natCast_mul hp.le,
      show ((8:ℕ):ℝ)*(1+2*(1/4)) = (↑(12:ℕ):ℝ) by norm_num,rpow_natCast]
  exact rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hu)) (by norm_num)

theorem exists_strip_density (hn : 0 < n) (i : ℕ) (hi : 1 ≤ i) (hu : i < n^8*n^4) :
    ∃ y ∈ cuts n, |(i:ℝ)*stripWidth n-y| ≤ period n/2 :=
  exists_mem_stripCuts_and_abs_sub_le_two (by positivity : 0 < n^4)
      (by unfold stripWidth;positivity)
    (strip_parameters hn).2.1 i hi hu

theorem abs_ramp_le (hn : 0 < n) {x x' y y' : ℝ} (hx : |x-x'| ≤ 1)
    (hy : |y-y'| ≤ stripWidth n) :
    |ramp n x y-ramp n x' y'| ≤ |x-x'|^(1/4:ℝ)+|y-y'|^(1/4:ℝ) := by
  have hs : 0 ≤ slope n := by unfold slope;positivity
  have hb : slope n*|y-y'| ≤ |y-y'|^(1/4:ℝ) := by
    by_cases he : y = y'
    · subst y';simp
    have hp : 0 < |y-y'| := abs_pos.mpr (sub_ne_zero.mpr he)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy 3)
      (pow_nonneg hs 4)
    rw [(strip_parameters hn).2.2.1] at hh
    have hc := mul_le_mul_of_nonneg_right hh hp.le
    rw [← rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 4),
      ← rpow_mul hp.le,show (1/4:ℝ)*4 = 1 by norm_num,rpow_one,
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,mul_pow]
    linarith
  have ha : |x-x'| ≤ |x-x'|^(1/4:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1)
  rw [ramp,ramp,add_sub_add_comm,← mul_sub]
  exact (abs_add_le _ _).trans (add_le_add ha (by rw [abs_mul,abs_of_nonneg hs];exact hb))

def stripRisk (n : ℕ) (h : ℝ → ℝ → ℝ) :=
  ∫⁻ x in Icc (0:ℝ) 1, ∫⁻ y in Icc (0:ℝ) 1, linearError x (slope n) (h x) y

theorem ofReal_sq_div_le_stripRisk (hn : 0 < n) {h : ℝ → ℝ → ℝ} (hc : ∀ x, respects (cuts n) (h x))
    :
    ENNReal.ofReal ((n:ℝ)^2/512) ≤ stripRisk n h := by
  have hp : 0 < period n := by unfold period;positivity
  have hw : 0 < stripWidth n := by unfold stripWidth;positivity
  have hs : 0 ≤ slope n := by unfold slope;positivity
  have he : (slope n)^2*(period n)^2 = (n:ℝ)^2 := by
    unfold slope period
    field_simp
  rw [← he]
  refine le_trans (b := ∫⁻ _x in Icc (0:ℝ) 1,
    ENNReal.ofReal ((slope n)^2*(period n)^2/512)) ?_ (lintegral_mono fun x =>
      le_strip hp hw (strip_parameters hn).2.1 (strip_parameters hn).1 hs x (hc x))
  simp [Real.volume_Icc]

theorem eventually_ofReal_lt_stripRisk (C : ℝ) : ∀ᶠ n in atTop, ∀ h,
    (∀ x, respects (cuts n) (h x)) →
    ENNReal.ofReal C < stripRisk n h := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (C*512)),eventually_gt_atTop (0:ℕ)]
    with n he hn
  intro h hh
  refine lt_of_lt_of_le ?_ (ofReal_sq_div_le_stripRisk hn hh)
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact (lt_div_iff₀ (by norm_num)).mpr he

end NonparametricBayes.RegressionTree

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BlockProfile

/-! # Charging variance defects to differences of responses
GV (2017), Theorem 12.17(iv), pp. 386–387. The normalized response is written at real precision, with scale factors that will telescope.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

def fit (z : ℝ) := z/(1+z)
def defect (z : ℝ) := fit z - fit z^2

theorem fit_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : fit x ≤ fit y := by
  have h := hx.trans hy
  rw [fit,fit,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem defect_eq {x : ℝ} (hx : 0 ≤ x) : defect x = x/(1+x)^2 := by
  unfold defect fit
  field_simp
  ring

theorem defect_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ defect x := by
  rw [defect_eq hx];positivity

theorem defect_charge_le {x y z C : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 < C)
    (hy : y ≤ C*x) (hz : 0 ≤ z) (hl : 2*z ≤ x) :
    defect y ≤ 2*C*(fit x - fit z) := by
  have hp := hx.trans hxy
  have ht : defect x ≤ 2*(fit x - fit (x/2)) := by
    rw [defect_eq hx,fit,fit]
    have ha : 0 < 1+x/2 := by positivity
    field_simp
    nlinarith
  have hu : defect y ≤ C*defect x := by
    rw [defect_eq hp,defect_eq hx,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hy (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2))
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (fit_mono hz (show z ≤ x/2 by linarith)) (fit x)) zero_le_two)
  exact (hu.trans (mul_le_mul_of_nonneg_left hh hc.le)).trans_eq (by ring)

def signal (r : ℝ) (k n i : ℕ) :=
  (n:ℝ) * ((i:ℝ)+1)^(-2*r) / (k:ℝ)^(2*r)

theorem signal_nonneg (r : ℝ) (k n i : ℕ) : 0 ≤ signal r k n i := by
  unfold signal;positivity

theorem signal_one (r : ℝ) (n i : ℕ) :
    signal r 1 n i = (n:ℝ)*(powerPrior r i:ℝ) := by
  rw [signal,Nat.cast_one,one_rpow,div_one]
  rfl

theorem signal_mul (r : ℝ) (k b n i : ℕ) :
    signal r (k*b) n i = signal r k n i / (b:ℝ)^(2*r) := by
  rw [signal,signal,Nat.cast_mul,mul_rpow (by positivity) (by positivity),div_div]

end NonparametricBayes.WhiteNoise

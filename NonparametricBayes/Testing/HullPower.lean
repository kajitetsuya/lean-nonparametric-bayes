/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Homogeneity of the power integral on convex mixtures
GV (2017), Lemma D.6, p. 539. The exponents are independent and the
upper bound may be infinite. Zero mixture mass is handled separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ}
  {S : Set (X → ℝ)} {a b : ℝ} {U : ℝ≥0∞}

def powerIntegral (μ : Measure X) (p q : X → ℝ) (a b : ℝ) :=
  ∫⁻ x, ENNReal.ofReal ((p x)^a) * ENNReal.ofReal ((q x)^b) ∂μ

theorem powerIntegral_mul {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    {c : ℝ} (hc : 0 ≤ c) :
    powerIntegral μ p (fun x => c*q x) a b =
      ENNReal.ofReal (c^b) * powerIntegral μ p q a b := by
  rw [powerIntegral,powerIntegral,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [Real.mul_rpow hc (hq x),ENNReal.ofReal_mul (Real.rpow_nonneg hc _),mul_left_comm]

/-- Convert a convex-hull bound into a homogeneous bound on all finite
nonnegative combinations. Zero weights and empty index types are allowed. -/
theorem powerIntegral_weighted_le [Fintype J] {q : J → X → ℝ}
    (hq : ∀ j, q j ∈ S) (hn : ∀ j x, 0 ≤ q j x) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hb : 0 < b) (h : ∀ g ∈ convexHull ℝ S, powerIntegral μ p g a b ≤ U) :
    powerIntegral μ p (fun x => ∑ j, w j * q j x) a b ≤ ENNReal.ofReal ((∑ j, w j)^b) * U := by
  let z := ∑ j, w j
  have hz : 0 ≤ z := Finset.sum_nonneg fun j _ => hw j
  rcases hz.eq_or_lt with e|hz
  · have he (j : J) : w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp e.symm j (Finset.mem_univ _)
    simp [powerIntegral,he,Real.zero_rpow hb.ne']
  let v := fun j => w j / z
  let g := fun x => ∑ j, v j * q j x
  have hv (j : J) : 0 ≤ v j := div_nonneg (hw j) hz.le
  have hs : ∑ j, v j = 1 := by
    unfold v
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hz.ne'
  have hg : g ∈ convexHull ℝ S := by
    refine mem_convexHull_of_exists_fintype v q hv hs hq ?_
    funext x
    simp [g,Finset.sum_apply]
  have he : (fun x => ∑ j, w j * q j x) = fun x => z*g x := by
    funext x
    simp only [g,v,Finset.mul_sum,← mul_assoc,mul_div_cancel₀ _ hz.ne']
  have hnn (x : X) : 0 ≤ g x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (hn j x)
  rw [he,powerIntegral_mul hnn hz.le]
  exact mul_le_mul_of_nonneg_left (h g hg) zero_le

end NonparametricBayes

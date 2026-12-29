/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalOverlap
public import NonparametricBayes.Divergence.TransformBounds

/-! # Exact normal affinity and Hellinger comparison
GV (2017), Lemma 2.7(i), pp. 20–21. The comparison is first
given for squared distance so it can be integrated over a design law.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace NonparametricBayes
open Hellinger
variable {v w : ℝ≥0}

theorem affinity_eq_normalOverlap (m n : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    affinity (gaussianReal m v) (gaussianReal n w) = normalOverlap m n v w := by
  have hp := gaussianReal_absolutelyContinuous m hv
  have hq := gaussianReal_absolutelyContinuous n hw
  have ht : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rw [← hellingerTransform_half_eq_affinity,transform_integral_eq hp hq ht]
  have hh : (∫ x, ((gaussianReal m v).rnDeriv volume x).toReal ^ (1/2:ℝ) *
      ((gaussianReal n w).rnDeriv volume x).toReal ^ ((1:ℝ)-1/2)) =
      ∫ x, normalOverlap m n v w *
        gaussianPDFReal (precisionCenter m n v w) (harmonicVariance v w) x := by
    apply integral_congr_ae
    filter_upwards [rnDeriv_gaussianReal m v,rnDeriv_gaussianReal n w] with x h1 h2
    simp only [h1,h2,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow,sqrt_gaussianPDFReal_eq_normalOverlap m n x
                              hv hw]
  rw [hh, integral_const_mul,integral_gaussianPDFReal_eq_one _
    (harmonicVariance_pos hv hw).ne',mul_one]

theorem overlap_deficit_le {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    1 - √x * exp (-y) ≤ (1-x) + y := by
  have h1 := Real.sqrt_le_one.mpr hx.2
  have h2 : x ≤ √x := by nlinarith [Real.sq_sqrt hx.1, Real.sqrt_nonneg x]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.sqrt_nonneg x),
    mul_le_mul_of_nonneg_right h1 hy]

theorem toReal_hellingerSq_le (m n : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (hellingerSq (gaussianReal m v) (gaussianReal n w)).toReal ≤
      ((m-n)^2 + 4*(√(v:ℝ)-√(w:ℝ))^2) / (√(v:ℝ)+√(w:ℝ))^2 := by
  let a := √(v:ℝ)
  let b := √(w:ℝ)
  let s := (v:ℝ)+w
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hs : 0 < s := by unfold s; positivity
  have he : a^2+b^2=s := by
    unfold a b s
    rw [Real.sq_sqrt v.coe_nonneg,Real.sq_sqrt w.coe_nonneg]
  have hx : 2*a*b/s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hs).mpr (by nlinarith [sq_nonneg (a-b)])⟩
  have hh := overlap_deficit_le hx (show 0 ≤ (m-n)^2/(4*s) by positivity)
  have hq : 1-2*a*b/s = (a-b)^2/s := by
    field_simp
    linarith
  have ht := affinity_eq_normalOverlap m n hv hw
  unfold affinity normalOverlap at ht
  rw [neg_div] at ht
  rw [hq] at hh
  refine le_trans (b := ((m-n)^2 + 4*(a-b)^2)/(2*s)) ?_ ?_
  · rw [add_div]
    have h1 : (m-n)^2/(2*s) = 2*((m-n)^2/(4*s)) := by field_simp;ring
    have h2 : 4*(a-b)^2/(2*s) = 2*((a-b)^2/s) := by field_simp;ring
    rw [h1,h2]
    change 1 - _ / 2 = √(2*a*b/s) * exp (-((m-n)^2/(4*s))) at ht
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (show (a+b)^2 ≤ 2*s by nlinarith [sq_nonneg (a-b)])

end NonparametricBayes

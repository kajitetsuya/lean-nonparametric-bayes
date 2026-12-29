/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ShapeProfile
public import NonparametricBayes.PolyaTree.PowerDepth

/-! # The correction scale for empirical CDF centering
Castillo (2017), Theorem 2, p. 2079. The relevant growth
factor is the larger of the square-root prior growth and
prior growth times the true split oscillation. This permits
a prior smoother than the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology
namespace NonparametricBayes

def correctionGrowth (b d : ℝ) := max d⁻¹ (b/d^2)

def correctionRate (b d : ℝ) := correctionGrowth b d / (√2/d)

def ShapeCeiling (a : ℕ → ℝ≥0) (d A : ℝ) :=
  ∀ j : ℕ, √(a j:ℝ)*d^j ≤ A*√(j+1:ℝ)

variable {P : Measure (ℕ → Bool)} {a : ℕ → ℝ≥0} {s : ℕ → ℝ}
    {b d e c C A H : ℝ} {n : ℕ}

theorem ShapeProfile.shapeCeiling_ceiling (hs : ShapeProfile a e A s) (hd : 0 < d) (he : d ≤ e) :
    ShapeCeiling a d A := hs.scale_le hd he

theorem correctionGrowth_ge (hd : d ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    1 ≤ correctionGrowth b d :=
  (one_le_inv₀ hd.1).mpr hd.2.le |>.trans (le_max_left _ _)

theorem correctionRate_mem (hd : d ∈ Ioo (0:ℝ) 1) (hbd : b < √2*d) :
    correctionRate b d ∈ Ioo (0:ℝ) 1 := by
  have hv := hd.1
  refine ⟨div_pos (zero_lt_one.trans_le (correctionGrowth_ge hd b)) (by positivity),?_⟩
  rw [correctionRate,div_lt_one (by positivity),correctionGrowth,max_lt_iff]
  constructor
  · rw [← one_div]
    exact div_lt_div_of_pos_right one_lt_sqrt_two hv
  field_simp
  rwa [mul_comm]

theorem ShapeCeiling.correction_le (ha : ShapeCeiling a d A)
    (hd : 0 < d) (hA : 0 ≤ A) (hb : 0 < b) (hC : 0 ≤ C) (hh : 0 < H) (j : ℕ) :
    4*H*√(a j:ℝ)*√(j+1:ℝ) + 2*C*(a j:ℝ)*b^j ≤
      (4*H*A+2*C*A^2)*(j+1:ℝ)*(correctionGrowth b d)^j := by
  have h₁ : √(a j:ℝ)*√(j+1:ℝ) ≤ A*(j+1:ℝ)*(d⁻¹)^j := by
    have he := mul_le_mul_of_nonneg_right (ha j) (sqrt_nonneg (j+1:ℝ))
    rw [mul_assoc A,mul_self_sqrt (by positivity)] at he
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  have h₂ : (a j:ℝ)*b^j ≤ A^2*(j+1:ℝ)*(b/d^2)^j := by
    have he := pow_le_pow_left₀ (by positivity) (ha j) 2
    rw [mul_pow,mul_pow,sq_sqrt (NNReal.coe_nonneg _),sq_sqrt (by positivity)] at he
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),← pow_mul d,mul_comm 2 j,pow_mul]
    linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ b^j)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_max_left d⁻¹ (b/d^2)) j) (by positivity))
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_max_right d⁻¹ (b/d^2)) j) (by positivity))
  unfold correctionGrowth
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*H),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*C)]

theorem CenteredSplits.abs_countCorrection_le [IsProbabilityMeasure P] {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b e c C) (ha : ShapeCeiling a d A)
    (hd : 0 < d) (hA : 0 ≤ A) (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H)
    (l : List Bool) : |countCorrection a y l| ≤
      (4*H*A+2*C*A^2)*(l.length+1:ℝ)*(correctionGrowth b d)^l.length := by
  have hp := h.positive_shape hc
  have he : |1-2*posteriorSplit a y l| ≤ 4*branchRadius P a n H l + 2*C*b^l.length := by
    rw [show 1-2*posteriorSplit a y l = -2*(posteriorSplit a y l-1/2) by ring,
      abs_mul,abs_neg,abs_of_pos zero_lt_two]
    linarith [abs_sub_le (posteriorSplit a y l) (shrinkSplit a n P l) (1/2),hu l,
      abs_shrinkSplit_le P n hp l,(h l).2.1]
  have ht := mul_le_mul_of_nonneg_left (sqrt_mul_branchRadius_le_sqrt_length hp hh P n l)
    (sqrt_nonneg (a l.length:ℝ))
  rw [← mul_assoc,mul_self_sqrt (NNReal.coe_nonneg _)] at ht
  rw [countCorrection,abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (NNReal.coe_nonneg _)).trans
    (le_trans ?_ (ha.correction_le hd hA hb hC hh _))
  linarith

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ClassWitness
public import Mathlib.Probability.Moments.Variance

/-! # Uniform replacement of empirical variances
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. The error uses uniform mean and second-moment deviations separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {G f : X → ℝ} {n : ℕ} {x : Fin n → X} {d e m q T t : ℝ}

def spread (m d e : ℝ) := e+d*(d+2*m)
def ceiling (q T : ℝ) := T^2*(1+q)

theorem moment_bounds (hg : Integrable G P) (hi : Integrable (fun z => G z^2) P)
    (hf : Measurable f) (h : ∀ z, |f z| ≤ G z) :
    MemLp f 2 P ∧ |∫ z, f z ∂P| ≤ (∫ z, G z ∂P) ∧
      (∫ z, f z^2 ∂P) ≤ (∫ z, G z^2 ∂P) := by
  have hu := square_integrable hi hf h
  have hv := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hu
  exact ⟨hv,abs_integral_le_integral_abs.trans
    (integral_mono (hv.integrable (by norm_num)).abs hg h),
    integral_mono hu hi fun z => (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (h z) 2)⟩

theorem abs_varianceRow_le_spread (hf : MemLp f 2 P) (hb : |∫ z, f z ∂P| ≤ m)
    (h₁ : |empirical f x - ∫ z, f z ∂P| ≤ d)
    (h₂ : |empirical (fun z => f z^2) x - ∫ z, f z^2 ∂P| ≤ e) :
    |varianceRow x f - variance f P| ≤ spread m d e := by
  let a := empirical f x
  let b := ∫ z, f z ∂P
  have hc : |a+b| ≤ d+2*m := by
    rw [show a+b = a-b+b+b by ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ hb)) hb).trans_eq (by ring))
  have ht : |a^2-b^2| ≤ d*(d+2*m) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul h₁ hc (abs_nonneg _) ((abs_nonneg _).trans h₁)
  rw [varianceRow,variance_eq_sub hf,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h₂ ht)

theorem variance_ceiling (hf : MemLp f 2 P) (hb : (∫ z, f z^2 ∂P) ≤ q)
    (he : |empirical (fun z => f z^2) x - ∫ z, f z^2 ∂P| ≤ 1) (ht : |t| ≤ T) :
    t^2*varianceRow x f ≤ ceiling q T ∧ t^2*variance f P ≤ ceiling q T := by
  have hq : 0 ≤ q := (integral_nonneg (μ := P) (f := fun z => f z ^ 2) fun z => sq_nonneg (f z)).trans hb
  have ht' := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht 2)
  have h (v : ℝ) (hv : v ≤ 1+q) : t^2*v ≤ ceiling q T :=
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ht' (by positivity))
  constructor
  · apply h
    unfold varianceRow
    linarith [(abs_le.mp he).2,sq_nonneg (empirical f x)]
  apply h
  rw [variance_eq_sub hf]
  change (∫ z, f z^2 ∂P) - (∫ z, f z ∂P)^2 ≤ _
  linarith [sq_nonneg (∫ z, f z ∂P)]

theorem variance_transform_le {v w b : ℝ} (hv : t^2*v ≤ b) (hw : t^2*w ≤ b)
    (ht : |t| ≤ T) (he : |v-w| ≤ e) :
    |exp (t^2*v/2)-exp (t^2*w/2)| ≤ T^2*e/2*exp (b/2) := by
  refine (exp_gap_le (by linarith : t^2*v/2 ≤ b/2) (by linarith : t^2*w/2 ≤ b/2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← sub_div,← mul_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (mul_le_mul
    ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht 2))
    he (abs_nonneg _) (sq_nonneg _)) (by norm_num)

end NonparametricBayes.LaplaceTransform

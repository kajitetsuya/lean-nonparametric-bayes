/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianDirections
public import NonparametricBayes.GaussianProcess.RotationBudget

/-! # One Gaussian rotation step
GV (2017), Theorem 11.20, pp. 319–320. At each point use
a supporting affine functional with nonnegative intercept.
The slope has variance at most one. Integrating the second
coordinate first avoids any measurable selection assumption.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def arcPoint (h : ℝ) (j : ℕ) (p : E × E) :=
  (ContinuousLinearMap.rotation (j*h) p).1

theorem arcPoint_eq_cos (h : ℝ) (i : ℕ) (p : E × E) :
    arcPoint h i p = cos h • arcPoint h (i+1) p -
      sin h • (ContinuousLinearMap.rotation (((i:ℝ)+1)*h) p).2 := by
  have ha : (i:ℝ)*h = ((i:ℝ)+1)*h-h := by ring
  unfold arcPoint
  simp only [ContinuousLinearMap.rotation_apply,Nat.cast_add,Nat.cast_one]
  conv_lhs => rw [ha,cos_sub,sin_sub]
  simp only [add_smul,sub_smul,smul_add,smul_smul,neg_smul]
  module

def stepWeight (g : E → ℝ) (h a : ℝ) (p : E × E) :=
  ENNReal.ofReal (exp (a * (cos h*g p.1 - g (cos h • p.1 - sin h • p.2))))

def arcWeight (g : E → ℝ) (h a : ℝ) (i : ℕ) (p : E × E) :=
  ENNReal.ofReal (exp (a * (cos h*g (arcPoint h (i+1) p) - g (arcPoint h i p))))

theorem arcWeight_eq (g : E → ℝ) (h a : ℝ) (i : ℕ) (p : E × E) :
    arcWeight g h a i p =
      stepWeight g h a (ContinuousLinearMap.rotation (((i:ℝ)+1)*h) p) := by
  rw [arcWeight,arcPoint_eq_cos h i,stepWeight]
  simp only [arcPoint,Nat.cast_add,Nat.cast_one]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurable_stepWeight {g : E → ℝ} (hg : Measurable g) (h a : ℝ) :
    Measurable (stepWeight g h a) := by unfold stepWeight; fun_prop

theorem measurable_arcWeight {g : E → ℝ} (hg : Measurable g) (h a : ℝ) (i : ℕ) :
    Measurable (arcWeight g h a i) := by
  simp_rw [funext (arcWeight_eq g h a i)]
  exact (measurable_stepWeight hg h a).comp
    (ContinuousLinearMap.rotation (E := E) (((i:ℝ)+1)*h)).measurable

def HasGaussianSupports (μ : Measure E) (g : E → ℝ) :=
  ∀ x, ∃ L : StrongDual ℝ E, dualSize μ L ≤ 1 ∧
    ∃ t : ℝ, 0 ≤ t ∧ g x = L x + t ∧ ∀ y, L y + t ≤ g y

variable [CompleteSpace E] {μ : Measure E} [IsGaussian μ] {g : E → ℝ}

theorem dual_exp_integral (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (t*L y)) ∂μ =
      ENNReal.ofReal (exp (dualSize μ L ^ 2*t^2/2)) := by
  have hi := mgf_pos_iff.mp (show 0 < mgf L μ t by rw [mgf_eq_exp hc]; exact exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (exp_pos _).le),
    ← mgf,mgf_eq_exp hc]

theorem lintegral_stepWeight_le (hc : (∫ x, x ∂μ) = 0) (hs : HasGaussianSupports μ g)
    {a : ℝ} (ha : 0 ≤ a) (h : ℝ) (x : E) :
    (∫⁻ y, stepWeight g h a (x,y) ∂μ) ≤ ENNReal.ofReal (exp ((a*h)^2/2)) := by
  obtain ⟨L,hL,t,ht,he,hl⟩ := hs x
  refine le_trans (b := ∫⁻ y, ENNReal.ofReal (exp (a*sin h*L y)) ∂μ) ?_ ?_
  · refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    change a*(cos h*g x-g (cos h • x-sin h • y)) ≤ _
    have hv := hl (cos h • x-sin h • y)
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hv
    rw [he,mul_assoc a]
    apply mul_le_mul_of_nonneg_left _ ha
    linarith [mul_le_mul_of_nonneg_right (cos_le_one h) ht]
  rw [dual_exp_integral hc]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hv : dualSize μ L ^ 2 ≤ 1 := by nlinarith [dualSize_nonneg μ L]
  rw [mul_pow,mul_pow]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity) hv).trans
    (mul_le_mul_of_nonneg_left sin_sq_le_sq (sq_nonneg _))) zero_le_two

theorem arcWeight_le (hc : (∫ x, x ∂μ) = 0) (hs : HasGaussianSupports μ g)
    (hg : Measurable g) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) (i : ℕ) :
    (∫⁻ p, arcWeight g h a i p ∂μ.prod μ) ≤ ENNReal.ofReal (exp ((a*h)^2/2)) := by
  have he := IsGaussian.map_rotation_eq_self hc (((i:ℝ)+1)*h)
  simp_rw [arcWeight_eq]
  rw [← lintegral_map (measurable_stepWeight hg h a)
    (ContinuousLinearMap.rotation (E := E) (((i:ℝ)+1)*h)).measurable,he,
    lintegral_prod _ (measurable_stepWeight hg h a).aemeasurable]
  exact (lintegral_mono (lintegral_stepWeight_le hc hs ha h)).trans (by simp)

end NonparametricBayes

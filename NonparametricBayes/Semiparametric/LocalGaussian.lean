/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalDistortion
public import NonparametricBayes.DirichletLimit.GaussianHalf

/-! # Correct location and exponential envelope of a quadratic experiment
GV (2017), Theorems 12.8 and 12.9, pp. 371, 375–376. Use an arbitrary localization scale s. For s equal to the square root of n, the score shift on the original scale is divided by the square root of n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

def location (θ s I G : ℝ) := θ + G/(s*I)
def spread (s I : ℝ) := (s*√I)⁻¹
/-- The variance `1 / (s ^ 2 * I)` of the normal limit. -/
def var (s I : ℝ) : ℝ≥0 := ⟨spread s I ^ 2,sq_nonneg _⟩
def target (θ s I G : ℝ) := gaussianReal (location θ s I G) (var s I)
/-- The weight `1 + (s * (t - θ)) ^ 2` on the local errors. -/
def weight (θ s t : ℝ) := 1+(s*(t-θ))^2
/-- The local quadratic log-likelihood with score `G` and information `I`. -/
def quadratic (θ s I G t : ℝ) := s*(t-θ)*G-I*(s*(t-θ))^2/2

theorem isProbabilityMeasure_target (θ s I G : ℝ) : IsProbabilityMeasure (target θ s I G) := by
  unfold target
  infer_instance

attribute [instance] isProbabilityMeasure_target

variable {s I c L G : ℝ}

theorem variance_eq (hI : 0 < I) (s : ℝ) : (var s I : ℝ) = (s^2*I)⁻¹ := by
  change ((s*√I)⁻¹)^2 = _
  rw [inv_pow,mul_pow,sq_sqrt hI.le]

theorem quadratic_eq (hs : 0 < s) (hI : 0 < I) (θ G t : ℝ) :
    quadratic θ s I G t = G^2/(2*I) - (t-location θ s I G)^2/(2*var s I) := by
  rw [variance_eq hI]
  unfold quadratic location
  field_simp
  ring

theorem map_location_eq_target (θ s I G : ℝ) :
    (gaussianReal 0 1).map (fun z => location θ s I G + spread s I*z) = target θ s I G := by
  have hm : Measurable (fun z => spread s I*z) := by fun_prop
  rw [show (fun z => location θ s I G + spread s I*z) =
      (location θ s I G + ·) ∘ (spread s I * ·) from rfl,
    ← Measure.map_map (by fun_prop) hm,gaussianReal_map_const_mul,
    gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
  rfl

theorem weight_nonneg (θ s t : ℝ) : 0 ≤ weight θ s t := by unfold weight;positivity

theorem integrable_exp_sq_div :
    Integrable (fun z : ℝ => exp (z^2/4)) (gaussianReal 0 1) := by
  have he := KieferCoupling.normal_half_mgf (t := 1/2) (by norm_num)
  unfold mgf at he
  simp only [show ∀ z : ℝ, 1/2*(z^2/2) = z^2/4 by intro z;ring] at he
  by_contra h
  exact (inv_pos.mpr (rpow_pos_of_pos (by norm_num : (0:ℝ) < 1-1/2)
    (KieferCoupling.half:ℝ))).ne' (he.symm.trans (integral_undef h))

theorem location_add_spread_eq_add_sqrt (hs : 0 < s) (hI : 0 < I) (θ G z : ℝ) :
    s*(location θ s I G + spread s I*z-θ) = G/I+z/√I := by
  unfold location spread
  field_simp
  ring

theorem quadratic_cap_le (hc : 0 < c) (hI : c ≤ I) (hG : |G| ≤ L)
    (hs : 0 < s) (θ z : ℝ) :
    c/8*weight θ s (location θ s I G + spread s I*z) ≤
      (c/8 + L^2/(4*c)) + z^2/4 := by
  have hp := hc.trans_le hI
  rw [weight,location_add_spread_eq_add_sqrt hs hp]
  have ht : c*((G/I)^2) ≤ L^2/c := by
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hc]
    have he := mul_le_mul ((sq_abs G).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hG 2))
      (pow_le_pow_left₀ hc.le hI 2) (sq_nonneg c) (sq_nonneg L)
    linarith
  have hq : c*(z/√I)^2 ≤ z^2 := by
    rw [div_pow,sq_sqrt hp.le,← mul_div_assoc,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hI (sq_nonneg z)]
  rw [show L^2/(4*c) = (L^2/c)/4 by ring]
  nlinarith [mul_nonneg hc.le (sq_nonneg (G/I-z/√I))]

end NonparametricBayes.LocalAsymptoticNormality

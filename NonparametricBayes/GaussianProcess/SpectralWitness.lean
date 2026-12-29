/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StationaryLaw
public import NonparametricBayes.GaussianProcess.EntropyObstruction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Spectral hypotheses for the scale-mixture obstruction
GV (2017), pp. 329 and 333, and Theorem 11.57(ii), p. 345.
Use a standard normal spectral density. The same spectrum works
with lower-tail exponents two and three. The zero function is
an admissible truth at every positive smoothness level.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

theorem charFun_gaussianReal_zero_eq_ofReal_squaredExp (x y : ℝ) :
    charFun (gaussianReal 0 1) (x-y) = (↑(squaredExp x y) : ℂ) := by
  rw [charFun_gaussianReal,squaredExp,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem gaussianReal_eq_withDensity_spectral :
    gaussianReal 0 1 = volume.withDensity
      (fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z)) :=
  gaussianReal_of_var_ne_zero _ one_ne_zero

theorem spectral_density_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2*π))⁻¹*exp (-x^2/2) := by
  simp [gaussianPDFReal]

theorem gaussianPDFReal_zero_antitoneOn (x : ℝ) :
    AntitoneOn (fun a => gaussianPDFReal 0 1 (a*x)) (Ioi 0) := by
  intro a ha b _ hab
  change gaussianPDFReal 0 1 (b*x) ≤ gaussianPDFReal 0 1 (a*x)
  rw [spectral_density_eq,spectral_density_eq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [mul_pow,mul_pow]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ha) hab 2) (sq_nonneg x)]

theorem integrable_exp_abs (c : ℝ) :
    Integrable (fun x => exp (c*|x|)) (gaussianReal 0 1) := by
  have hp := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c
  have hn := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c)
  refine (hp.add hn).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Pi.add_apply]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem exists_exp_le_gaussianPDFReal_zero {v : ℝ} (hv : 2 ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C*exp (-(|x|^v)) ≤ gaussianPDFReal 0 1 x := by
  refine ⟨(√(2*π))⁻¹*exp (-1),by positivity,fun x => ?_⟩
  rw [spectral_density_eq,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rcases le_total |x| 1 with h|h
  · have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at ht
    linarith [rpow_nonneg (abs_nonneg x) v]
  have ht := rpow_le_rpow_of_exponent_le h hv
  rw [rpow_two,sq_abs] at ht
  nlinarith [sq_nonneg x]

theorem integrable_exp_abs_rpow (γ r : ℝ) :
    Integrable (fun z : ℝ => exp (γ*|z|^r) *
      ‖∫ x : ℝ, Complex.exp (-Complex.I * z * x) * (0:ℂ)‖^2) volume := by
  simp

def rescaledPath (p : ℝ × (ℕ → ℝ)) : C(Icc (0:ℝ) 1, ℝ) :=
  ⟨fun x => stationaryDraw (p.1*x.val) p.2,
    (continuous_stationaryDraw p.2).comp (continuous_const.mul continuous_subtypeVal)⟩

theorem measurable_rescaledPath : Measurable rescaledPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact measurable_uncurry_stationaryDraw.comp
    (show Measurable (fun p : ℝ × (ℕ → ℝ) => (p.1*x.val,p.2)) by fun_prop)

theorem eventually_not_mixedSieve_featureLaw {p C B : ℝ} {r w : ℕ → ℝ}
    (hc : 0 < C) (hb : 0 < B) (hp : 0 ≤ p) (hp' : p < 1/2)
    (hw : ∀ᶠ n in atTop, 0 < w n ∧ w n ≤ B*powerLogRate (1/2) 1 n)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ C*w n*(log n)^p)
    (ht : ∀ᶠ n : ℕ in atTop, 8 ≤ n*(w n)^2) :
    ∀ᶠ n in atTop, ¬MixedSieve featureLaw rescaledPath n (r n) (n*(w n)^2) := by
  have := isProbabilityMeasure_featureLaw
  refine squaredExpField_featureLaw.eventually_not_mixedSieve_sq (fun f x => f x) ?_ rescaledPath
    (fun _ => ae_of_all _ fun _ _ => rfl) hc hb hp hp' hw hr ht
  intro f g x
  rw [← Real.dist_eq,dist_comm]
  exact ContinuousMap.dist_apply_le_dist x

end NonparametricBayes

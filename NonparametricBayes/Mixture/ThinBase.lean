/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A continuous positive base with extremely small tails
GV (2017), condition (9.5), p. 240, and the partition-mass
step on pp. 247–248. The base is finite and has a strictly
positive continuous density on the whole line.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

def thinWeight (x : ℝ) := ENNReal.ofReal (exp (-exp (x^2)))

def thinBase := (gaussianReal 0 1).withDensity thinWeight

theorem thinWeight_measurable : Measurable thinWeight := by
  unfold thinWeight
  fun_prop

theorem exists_thinBase_density :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      thinBase = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  refine ⟨fun x => gaussianPDFReal 0 1 x*exp (-exp (x^2)),?_,
    fun x => mul_pos (gaussianPDFReal_pos _ _ x one_ne_zero) (exp_pos _),?_⟩
  · simp only [gaussianPDFReal_def]
    fun_prop
  rw [thinBase,gaussianReal_of_var_ne_zero _ one_ne_zero,← withDensity_mul _
    (measurable_gaussianPDF _ _) thinWeight_measurable]
  simp only [Pi.mul_def,gaussianPDF,thinWeight,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem measure_thinBase_le {S : Set ℝ} (hs : MeasurableSet S) {r : ℝ}
    (h : ∀ x ∈ S, r^2 ≤ x^2) :
    thinBase S ≤ ENNReal.ofReal (exp (-exp (r^2))) := by
  rw [thinBase,withDensity_apply _ hs]
  let C := ENNReal.ofReal (exp (-exp (r^2)))
  have he : ∀ᵐ x ∂(gaussianReal 0 1).restrict S, thinWeight x ≤ C := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (h x hx))))
  refine (lintegral_mono_ae (g := fun _ => C) he).trans ?_
  rw [setLIntegral_const]
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

theorem isFiniteMeasure_thinBase : IsFiniteMeasure thinBase :=
  ⟨lt_of_le_of_lt (measure_thinBase_le MeasurableSet.univ (r := 0)
    (fun x _ => by simpa using sq_nonneg x)) ENNReal.ofReal_lt_top⟩

theorem thinBase_pos : 0 < thinBase.real univ := by
  have hi := isFiniteMeasure_thinBase
  have h : gaussianReal 0 1 ≪ thinBase :=
    withDensity_absolutelyContinuous' thinWeight_measurable.aemeasurable
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
  refine ENNReal.toReal_pos (fun he => ?_) (measure_ne_top _ _)
  have ht := h he
  simp at ht

theorem thinBase_le {r : ℝ} (hr : 0 ≤ r) :
    thinBase.real (Ici r) ≤ exp (-exp (r^2)) := by
  have hh := measure_thinBase_le (measurableSet_Ici (a := r)) (r := r)
    (fun x hx => pow_le_pow_left₀ hr hx 2)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

theorem measureReal_thinBase_le {r : ℝ} (hr : 0 ≤ r) :
    thinBase.real (Icc (-r) r)ᶜ / thinBase.real univ ≤
      (thinBase.real univ)⁻¹*exp (-(1/6:ℝ)*r^6) := by
  have hh := measure_thinBase_le (measurableSet_Icc (a := -r) (b := r)).compl (r := r) (by
    intro x hx
    have he : r ≤ |x| := le_of_not_ge (fun ht => hx (abs_le.mp ht))
    exact (pow_le_pow_left₀ hr he 2).trans_eq (sq_abs _))
  have hm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (hm.trans (exp_le_exp.mpr ?_)) (inv_nonneg.mpr measureReal_nonneg)
  have he := Real.pow_div_factorial_le_exp (r^2) (sq_nonneg r) 3
  norm_num [Nat.factorial] at he
  linarith

end NonparametricBayes

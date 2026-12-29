/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TemperedLimit

/-! # Two prices for a single coordinate of a fractional update
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1 and 3, PDF pp. 6–8. One can pay a local mass
price or the prior's mean comparison cost. In the latter case
the argument integrates a negative exponential.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw

variable {Θ : Type*} [MeasurableSpace Θ] {M : Measure Θ} [IsProbabilityMeasure M]
    {D : Θ → ℝ} {b : ℝ}

omit [IsProbabilityMeasure M] in
theorem le_mass_reserve {S : Set Θ} (hs : MeasurableSet S) {a : ℝ}
    (hm : e (-a) ≤ M S) (hd : ∀ u ∈ S, D u ≤ b) :
    e (-(a+b)) ≤ TemperedPosterior.reserve M D := by
  rw [neg_add,add_comm,e_add]
  refine (mul_le_mul' le_rfl hm).trans ?_
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' hs fun u hu => e_mono (neg_le_neg (hd u hu))).trans
    (setLIntegral_le_lintegral S _)

theorem le_mean_reserve (hi : Integrable D M) (hm : (∫ u, D u ∂M) ≤ b) :
    e (-b) ≤ TemperedPosterior.reserve M D := by
  let g (u) := exp (-b) * (1+b-D u)
  have hg : Integrable g M := ((integrable_const _).sub hi).const_mul _
  have he : exp (-b) ≤ ∫ u, g u ∂M := by
    unfold g
    rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_const,probReal_univ,
      one_smul]
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  have h₁ : (∫ u, g u ∂M) ≤ ∫ u, max (g u) 0 ∂M :=
    integral_mono hg (hg.sup (integrable_const _)) (fun _ => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun u => max (g u) 0) M from
    hg.sup (integrable_const _)) (ae_of_all _ fun _ => le_max_right _ _)]
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal (max_le ?_ (exp_pos _).le)
  have hl : 1+b-D u ≤ exp (b-D u) := by linarith [add_one_le_exp (b-D u)]
  exact (mul_le_mul_of_nonneg_left hl (exp_pos (-b)).le).trans_eq
    (by rw [← exp_add,show -b+(b-D u) = -D u by ring])

variable {H : Measure ℝ} [IsProbabilityMeasure H] {ρ t s g : ℝ}

theorem coordinate_mean_le (hr : 0 < ρ) (hu : ρ < 1) {V : ℝ}
    (hm : moment H 2 ≤ ENNReal.ofReal V) (hv : 0 ≤ V) :
    e (-(price ρ*t^2*(s^2*V+g^2))) ≤ comparisonMass (scaleLaw H s) ρ t g := by
  let d := fun z => price ρ/2*(t*(z-g))^2
  have hp := price_pos hr hu
  have hd (z) : 0 ≤ d z := by unfold d;positivity
  have he : (∫⁻ z, ENNReal.ofReal (d z) ∂scaleLaw H s) ≤
      ENNReal.ofReal (price ρ*t^2*(s^2*V+g^2)) := by
    refine le_trans (b := ∫⁻ z, ENNReal.ofReal (price ρ*t^2) *
      (ENNReal.ofReal (z^2)+ENNReal.ofReal (g^2)) ∂scaleLaw H s) (lintegral_mono fun z => ?_) ?_
    · rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold d
      nlinarith [mul_nonneg (by positivity : 0 ≤ price ρ*t^2) (sq_nonneg (z+g))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,
      scale_square_eq,lintegral_const,measure_univ,mul_one,ENNReal.ofReal_mul (by positivity :
      0 ≤ price ρ*t^2),ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg s)]
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hm) le_rfl)
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (show Measurable d by unfold d;fun_prop).aestronglyMeasurable
    (ae_of_all _ hd)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hd),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  exact le_mean_reserve hi he

omit [IsProbabilityMeasure H] in
theorem coordinate_interval_le (hr : 0 < ρ) (hu : ρ < 1) {x w d a : ℝ}
    (hm : e (-a) ≤ H (Icc x (x+w))) (hd : ∀ z ∈ Icc x (x+w), (s*z-g)^2 ≤ d) :
    e (-(a+price ρ/2*t^2*d)) ≤ comparisonMass (scaleLaw H s) ρ t g := by
  let S := {u | (u-g)^2 ≤ d}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  refine le_mass_reserve hs (a := a) ?_ ?_
  · rw [scaleLaw,Measure.map_apply (by fun_prop) hs]
    exact hm.trans (measure_mono hd)
  intro u h
  have hp := price_pos hr hu
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end NonparametricBayes.TemperedPosterior

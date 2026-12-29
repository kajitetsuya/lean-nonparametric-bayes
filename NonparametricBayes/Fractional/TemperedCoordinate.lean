/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.ExponentialComparison
public import NonparametricBayes.Series.PosteriorBlock

/-! # Fractional Gaussian shifts on a single coordinate
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equations (1), (7), and Theorem 1, PDF pp. 4–6. The
exponential moment statement keeps both the inverse temperature
and the sensitivity explicit. At temperature one the update agrees
pointwise with the ordinary Gaussian posterior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries

def weight (ρ t y f : ℝ) := e (ρ * score t y f)

theorem weight_measurable (ρ t : ℝ) : Measurable (Function.uncurry (weight ρ t)) := by
  unfold weight Function.uncurry score e
  fun_prop

def scalar (M : Measure ℝ) [IsProbabilityMeasure M] (ρ t : ℝ) :=
  updateKernel M (weight ρ t) (weight_measurable ρ t) (Kernel.const _ M)

theorem isMarkovKernel_scalar (M : Measure ℝ) [IsProbabilityMeasure M] (ρ t : ℝ) :
    IsMarkovKernel (scalar M ρ t) := by unfold scalar;infer_instance

attribute [local instance] isMarkovKernel_scalar isMarkovKernel_observe isMarkovKernel_reverseLaw

theorem scalar_one (M : Measure ℝ) [IsProbabilityMeasure M] (t : ℝ) :
    scalar M 1 t = reverseLaw M t := by
  have he : weight 1 t = likelihood t := by funext y f;rw [weight,one_mul];rfl
  ext y : 1
  simp only [scalar,reverseLaw,updateKernel_apply,he]

theorem scalar_normalizer_mem_Ioo (M : Measure ℝ) [IsProbabilityMeasure M]
    (ρ t y : ℝ) (hr : 0 ≤ ρ) : (∫⁻ f, weight ρ t y f ∂M) ∈ Ioo 0 ∞ := by
  have hm : Measurable (weight ρ t y) := (weight_measurable ρ t).comp measurable_prodMk_left
  constructor
  · by_contra! h
    obtain ⟨f,hf⟩ := ((lintegral_eq_zero_iff hm).mp (nonpos_iff_eq_zero.mp h)).exists
    exact (e_pos _).ne' (show weight ρ t y f = 0 from hf)
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => e (ρ*(y^2/2))) ?_) ?_
  · intro f
    rw [weight,score_eq]
    exact e_mono (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr)
  simp [e]

def benefit (ρ : ℝ) := ρ*(1-ρ)/4
def price (ρ : ℝ) := ρ*(1+ρ)/2+ρ^3/(1-ρ)

theorem benefit_pos {ρ : ℝ} (hr : 0 < ρ) (hu : ρ < 1) : 0 < benefit ρ :=
  div_pos (mul_pos hr (sub_pos.mpr hu)) (by norm_num)

theorem price_pos {ρ : ℝ} (hr : 0 < ρ) (hu : ρ < 1) : 0 < price ρ :=
  add_pos (by positivity) (div_pos (by positivity) (sub_pos.mpr hu))

theorem sq_le_price {ρ : ℝ} (hr : 0 < ρ) (hu : ρ < 1) (x z : ℝ) :
    ρ*(z^2-x^2)/2 + (ρ*(x-z))^2/2 + benefit ρ*x^2 ≤ price ρ*z^2 := by
  have hx := sq_nonneg ((1-ρ)*x+2*ρ*z)
  unfold benefit price
  field_simp
  linarith only [hx]

theorem lintegral_shift_eq_e (m a b : ℝ) :
    (∫⁻ y, e (b+a*y) ∂gaussianReal m 1) = e (b+(m*a+a^2/2)) := by
  simp_rw [e_add b]
  unfold e
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normal_mgf_lintegral,NNReal.coe_one,one_mul]

theorem lintegral_observe_le_one {ρ : ℝ} (hr : 0 < ρ) (hu : ρ < 1) (t g u f : ℝ) :
    (∫⁻ y, e ((-2*(price ρ/2*(t*(u-g))^2) - ρ*score t y u) +
      (ρ*score t y f + benefit ρ*(t*(f-g))^2)) ∂observe t g) ≤ 1 := by
  let B := -price ρ*(t*(u-g))^2 + benefit ρ*(t*(f-g))^2 + ρ*((t*u)^2-(t*f)^2)/2
  let a := ρ*(t*(f-g)-t*(u-g))
  have he (y) : (-2*(price ρ/2*(t*(u-g))^2) - ρ*score t y u) +
      (ρ*score t y f + benefit ρ*(t*(f-g))^2) = B+a*y := by
    unfold score B a
    ring
  simp_rw [he]
  rw [observe_apply,lintegral_shift_eq_e]
  refine le_trans (e_mono ?_) (e_zero.le)
  unfold a B
  linarith only [sq_le_price hr hu (t*(f-g)) (t*(u-g))]

theorem scalar_le (M : Measure ℝ) [IsProbabilityMeasure M] {ρ : ℝ}
    (hr : 0 < ρ) (hu : ρ < 1) (t g : ℝ) :
    (TemperedPosterior.reserve M (fun u => price ρ/2*(t*(u-g))^2))^2 *
      (∫⁻ y, ∫⁻ f, e (benefit ρ*(t*(f-g))^2) ∂scalar M ρ t y ∂observe t g) ≤ 1 := by
  exact exponential_le (M := M) (P := observe t g)
    (w := fun y u => ρ*score t y u) (G := fun f => benefit ρ*(t*(f-g))^2)
    (D := fun u => price ρ/2*(t*(u-g))^2)
    (by unfold Function.uncurry score;fun_prop) (by fun_prop) (by fun_prop)
    (fun y => scalar_normalizer_mem_Ioo M ρ t y hr.le) (lintegral_observe_le_one hr hu t g)
      (fun _ => M)

end NonparametricBayes.TemperedPosterior

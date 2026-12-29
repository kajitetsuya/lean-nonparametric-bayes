/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The Stein equation for centered normal laws
Used for Rosa (2026), arXiv:2609.37939v1, Lemma 1, PDF p. 7–8. For a bounded continuous function g with mean zero under the normal law with variance σ², the equation σ²f'(x)-xf(x) = σ²g(x) has a bounded solution with a bounded continuous derivative. The bounds are sup|f| ≤ σ√(π/2) sup|g| and sup|f'| ≤ 2 sup|g|.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.SteinNormal

/-- The weight of the normal law, without the constant. -/
def weight (σ x : ℝ) : ℝ := Real.exp (-(1/(2*σ^2))*x^2)

/-- The solution of the Stein equation. -/
def solution (σ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := (weight σ x)⁻¹*∫ s in Iic x, weight σ s*g s

variable {σ : ℝ} {g : ℝ → ℝ} {B : ℝ}

theorem weight_pos (x : ℝ) : 0 < weight σ x := Real.exp_pos _

theorem continuous_weight : Continuous (weight σ) := by unfold weight; fun_prop

theorem integrable_weight (hσ : 0 < σ) : Integrable (weight σ) := integrable_exp_neg_mul_sq (by positivity)

theorem integrable_product (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B) : Integrable fun s => weight σ s*g s :=
  (integrable_weight hσ).mul_bdd (c := B) hg.aestronglyMeasurable (ae_of_all _ hB)

theorem hasDerivAt_weight (hσ : 0 < σ) (x : ℝ) : HasDerivAt (weight σ) (-(x/σ^2)*weight σ x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(1/(2*σ^2)))).exp
  refine h.congr_deriv ?_
  unfold weight
  simp only [Pi.pow_apply,id_eq]
  field_simp
  ring

theorem hasDerivAt_integral_restrict (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B)
    (x : ℝ) : HasDerivAt (fun x => ∫ s in Iic x, weight σ s*g s) (weight σ x*g x) x := by
  have hi := integrable_product hσ hg hB
  have h₁ : (fun x => ∫ s in Iic x, weight σ s*g s) = fun x => (∫ s in Iic 0, weight σ s*g s)+∫ s in (0)..x, weight σ s*g s := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [h₁]
  have hc : Continuous fun s => weight σ s*g s := continuous_weight.mul hg
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- **The Stein equation.** -/
theorem hasDerivAt_solution (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B) (x : ℝ) :
    HasDerivAt (solution σ g) (x/σ^2*solution σ g x+g x) x := by
  have h :=
      ((hasDerivAt_weight hσ x).inv (weight_pos x).ne').mul
        (hasDerivAt_integral_restrict hσ hg hB x)
  refine h.congr_deriv ?_
  have h₁ := (weight_pos (σ := σ) x).ne'
  simp only [solution,Pi.inv_apply]
  field_simp

theorem square_split_eq (hσ : 0 < σ) (x u : ℝ) : weight σ (x+u) =
    weight σ x*(weight σ u*Real.exp (-(x*u/σ^2))) := by
  unfold weight
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The scaled upper tail of the weight. -/
theorem tail_le (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) : (weight σ x)⁻¹*∫ s in Ioi x, weight σ s ≤ σ*√(Real.pi/2) := by
  have h₁ : ∫ s in Ioi x, weight σ s = ∫ u in Ioi 0, weight σ (x+u) := by
    have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb (measurableEmbedding_addLeft x) (weight σ) (Ioi x)
    rw [← h]
    congr 2
    ext u
    simp
  have h₂ : ∫ u in Ioi 0, weight σ (x+u) ≤ ∫ u in Ioi 0, weight σ x*weight σ u := by
    refine setIntegral_mono_on ((integrable_weight hσ).comp_add_left x).integrableOn ((integrable_weight hσ).const_mul _).integrableOn measurableSet_Ioi fun u hu => ?_
    rw [square_split_eq hσ]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (weight_pos u).le ?_) (weight_pos x).le
    have : 0 ≤ x*u/σ^2 := div_nonneg (mul_nonneg hx (le_of_lt hu)) (sq_nonneg σ)
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h₃ : ∫ u in Ioi 0, weight σ u = σ*√(Real.pi/2) := by
    have h := integral_gaussian_Ioi (1/(2*σ^2))
    unfold weight
    rw [h,show Real.pi/(1/(2*σ^2)) = (2*σ)^2*(Real.pi/2) by field_simp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring
  rw [integral_const_mul,h₃] at h₂
  rw [h₁,inv_mul_le_iff₀ (weight_pos x)]
  exact h₂

theorem tendsto_weight_atTop (hσ : 0 < σ) : Tendsto (weight σ) atTop (𝓝 0) := by
  unfold weight
  refine Real.tendsto_exp_atBot.comp ?_
  exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))

/-- The scaled upper tail of the weight times the point. -/
theorem mul_tail_le (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) : x*((weight σ x)⁻¹*∫ s in Ioi x, weight σ s) ≤ σ^2 := by
  have h₀ (s : ℝ) : HasDerivAt (fun s => -(σ^2*weight σ s)) (s*weight σ s) s := by
    refine ((hasDerivAt_weight hσ s).const_mul (σ^2)).neg.congr_deriv ?_
    field_simp
  have h₁ : Tendsto (fun s => -(σ^2*weight σ s)) atTop (𝓝 0) := by
    simpa using ((tendsto_weight_atTop hσ).const_mul (σ^2)).neg
  have h₂ : IntegrableOn (fun s => s*weight σ s) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ => h₀ s) (fun s hs => mul_nonneg (hx.trans (le_of_lt hs)) (weight_pos s).le) h₁
  have h₃ : ∫ s in Ioi x, s*weight σ s = σ^2*weight σ x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => h₀ s) h₂ h₁]
    ring
  have h₄ : x*∫ s in Ioi x, weight σ s ≤ σ^2*weight σ x := by
    rw [← h₃,← integral_const_mul]
    exact setIntegral_mono_on ((integrable_weight hσ).const_mul _).integrableOn h₂ measurableSet_Ioi fun s hs => mul_le_mul_of_nonneg_right (le_of_lt hs) (weight_pos s).le
  rw [mul_left_comm,inv_mul_le_iff₀ (weight_pos x),mul_comm (weight σ x)]
  exact h₄

theorem tail_bound_le (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B) (x : ℝ) :
    abs (∫ s in Ioi x, weight σ s*g s) ≤ B*∫ s in Ioi x, weight σ s := by
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (integrable_product hσ hg hB).norm.integrableOn ((integrable_weight hσ).const_mul _).integrableOn fun s => ?_)
  change abs (weight σ s*g s) ≤ B*weight σ s
  rw [abs_mul,abs_of_pos (weight_pos s),mul_comm]
  exact mul_le_mul_of_nonneg_right (hB s) (weight_pos s).le

theorem weight_neg (x : ℝ) : weight σ (-x) = weight σ x := by simp [weight]

/-- The solution at a point is a scaled tail integral, on the side of the point. -/
theorem abs_solution_le (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B)
    (h₀ : ∫ s, weight σ s*g s = 0) (x : ℝ) : abs (solution σ g x) ≤
      B*((weight σ (abs x))⁻¹*∫ s in Ioi (abs x), weight σ s) := by
  have hi := integrable_product hσ hg hB
  have h₁ : abs (∫ s in Iic x, weight σ s*g s) ≤ B*∫ s in Ioi (abs x), weight σ s := by
    rcases le_total 0 x with hx | hx
    · have h := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
      rw [h₀] at h
      rw [eq_neg_of_add_eq_zero_left h,abs_neg,abs_of_nonneg hx]
      exact tail_bound_le hσ hg hB x
    · have h := integral_comp_neg_Ioi (-x) fun s => weight σ s*g s
      rw [neg_neg] at h
      rw [← h,abs_of_nonpos hx]
      simp only [weight_neg]
      exact tail_bound_le hσ (hg.comp continuous_neg) (fun s => hB (-s)) (-x)
  have h₂ : weight σ (abs x) = weight σ x := by simp [weight]
  rw [solution,abs_mul,abs_of_pos (inv_pos.mpr (weight_pos x)),h₂]
  exact (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr (weight_pos x)).le).trans (le_of_eq (by ring))

/-- **The bound for the solution.** -/
theorem solution_le (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B) (h₀ : ∫ s, weight σ s*g s = 0) (x : ℝ) : abs (solution σ g x) ≤ σ*√(Real.pi/2)*B := by
  rw [mul_comm _ B]
  exact (abs_solution_le hσ hg hB h₀ x).trans
      (mul_le_mul_of_nonneg_left (tail_le hσ (abs_nonneg x)) ((abs_nonneg _).trans (hB 0)))

/-- **The bound for the derivative of the solution.** -/
theorem slope_le (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B) (h₀ : ∫ s, weight σ s*g s = 0) (x : ℝ) : abs (x/σ^2*solution σ g x+g x) ≤ 2*B := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h₁ : abs (x/σ^2*solution σ g x) ≤ B := by
    rw [abs_mul,abs_div,abs_of_pos (show 0 < σ^2 by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc abs x*abs (solution σ g x) ≤
           abs x*(B*((weight σ (abs x))⁻¹*∫ s in Ioi (abs x), weight σ s)) :=
             mul_le_mul_of_nonneg_left (abs_solution_le hσ hg hB h₀ x) (abs_nonneg x)
      _ = B*(abs x*((weight σ (abs x))⁻¹*∫ s in Ioi (abs x), weight σ s)) := by ring
      _ ≤ B*σ^2 := mul_le_mul_of_nonneg_left (mul_tail_le hσ (abs_nonneg x)) hB₀
  linarith [abs_add_le (x/σ^2*solution σ g x) (g x),hB x]

theorem continuous_solution (hσ : 0 < σ) (hg : Continuous g) (hB : ∀ x, abs (g x) ≤ B) : Continuous (solution σ g) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_solution hσ hg hB x).continuousAt

/-- An integral under the normal law, with the weight. -/
theorem integral_normal (hσ : 0 < σ) (h : ℝ → ℝ) : ∫ x, h x ∂gaussianReal 0 (Real.toNNReal (σ^2)) = (√(2*Real.pi*σ^2))⁻¹*∫ s, weight σ s*h s := by
  have hv : Real.toNNReal (σ^2) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [integral_gaussianReal_eq_integral_smul hv,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal,smul_eq_mul,Real.coe_toNNReal _ (sq_nonneg σ),weight,sub_zero]
  rw [mul_assoc]
  congr 3
  field_simp

/-- **The solution of the Stein equation** for a function minus its mean under the normal law. -/
theorem exists_solution (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) (hb : ∀ x, abs (h x) ≤ 1) :
    ∃ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧ Continuous f' ∧ (∀ x, abs (f x) ≤ σ*√(2*Real.pi)) ∧ (∀ x, abs (f' x) ≤ 4) ∧ ∀ x, σ^2*f' x-x*f x = σ^2*(h x-∫ y, h y ∂gaussianReal 0 (Real.toNNReal (σ^2))) := by
  set m := ∫ y, h y ∂gaussianReal 0 (Real.toNNReal (σ^2)) with hm
  have hm₁ : abs m ≤ 1 := by
    have h₁ := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 (Real.toNNReal (σ^2))) (f := h) (C := 1) (ae_of_all _ hb)
    simpa using h₁
  have hg : Continuous fun x => h x-m := hh.sub continuous_const
  have hB (x : ℝ) : abs (h x-m) ≤ 2 := (abs_sub _ _).trans (by linarith [hb x])
  have h₀ : ∫ s, weight σ s*(h s-m) = 0 := by
    have h₂ : ∫ x, (h x-m) ∂gaussianReal 0 (Real.toNNReal (σ^2)) = 0 := by
      rw [integral_sub (Integrable.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ hb)) (integrable_const m)]
      simp [← hm]
    rw [integral_normal hσ] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
  refine ⟨solution σ fun x => h x-m,fun x => x/σ^2*solution σ (fun x => h x-m) x+(h x-m),
      hasDerivAt_solution hσ hg
        hB,((continuous_id.div_const _).mul (continuous_solution hσ hg hB)).add hg,fun x => ?_,fun x
          => ?_,fun x => ?_⟩
  · refine (solution_le hσ hg hB h₀ x).trans (le_of_eq ?_)
    rw [show 2*Real.pi = 2^2*(Real.pi/2) by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    ring
  · exact (slope_le hσ hg hB h₀ x).trans (by norm_num)
  · field_simp
    ring

end NonparametricBayes.SteinNormal
end

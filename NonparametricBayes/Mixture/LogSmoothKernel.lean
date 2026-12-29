/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.AtomicMixture
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Kernels with a log density of polynomial growth
Used for Ascolani (2026), arXiv:2606.29109v1, Conditions (B1) and (B2), PDF p. 5. A positive differentiable density has an envelope over a bounded set of locations if the derivative of its logarithm grows at most like a power and the density has exponential moments of this power. The second and third derivatives in the paper are not needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes.LogSmoothKernel
open AtomicMixture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {f : E → ℝ} {R β : ℝ}

/-- The conditions of the paper on the kernel that are needed here. -/
structure LogSmooth (ρ : Measure E) (f : E → ℝ) (R β : ℝ) : Prop where
  pos : ∀ x, 0 < f x
  differentiable : Differentiable ℝ f
  mass : ∫ x, f x ∂ρ = 1
  growth : ∀ x, ‖fderiv ℝ (fun y => log (f y)) x‖ ≤ R*(1+‖x‖)^β
  moments : ∀ M : ℝ, Integrable (fun x => exp (M*‖x‖^β)*f x) ρ

/-- The bound for the derivative of the log density near a point. -/
def slope (R β b : ℝ) (x : E) : ℝ := R*(1+‖x‖+b)^β

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slope_nonneg {b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) (x : E) : 0 ≤ slope R β b x := mul_nonneg hR (rpow_nonneg (by positivity) _)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slope_le {b : ℝ} (hR : 0 ≤ R) (hβ : 0 ≤ β) (hb : 0 ≤ b) (x : E) : slope R β b x ≤ R*2^β*(1+b)^β+R*2^β*‖x‖^β := by
  have h₁ : (1+‖x‖+b)^β ≤ 2^β*(1+b)^β+2^β*‖x‖^β := by
    rw [← mul_rpow (by norm_num) (by positivity),← mul_rpow (by norm_num) (norm_nonneg x)]
    rcases le_total ‖x‖ (1+b) with h | h
    · exact (rpow_le_rpow (by positivity) (by linarith) hβ).trans (le_add_of_nonneg_right (by positivity))
    · exact (rpow_le_rpow (by positivity) (by linarith) hβ).trans (le_add_of_nonneg_left (by positivity))
  calc _ ≤ R*(2^β*(1+b)^β+2^β*‖x‖^β) := mul_le_mul_of_nonneg_left h₁ hR
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem abs_le_slope (hf : ∀ x, 0 < f x) (hd : Differentiable ℝ f)
    (hg : ∀ x, ‖fderiv ℝ (fun y => log (f y)) x‖ ≤ R*(1+‖x‖)^β) (hR : 0 ≤ R) (hβ : 0 ≤ β) {b : ℝ}
      (x : E) {θ η : E} (hθ : ‖θ‖ ≤ b) (hη : ‖η‖ ≤ b) :
    abs (log (f (x-θ))-log (f (x-η))) ≤ slope R β b x*‖θ-η‖ := by
  have h₁ : ∀ y ∈ Metric.closedBall x b, ‖fderiv ℝ (fun y => log (f y)) y‖ ≤ slope R β b x := fun y hy => by
    refine (hg y).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ hβ) hR)
    have h₂ : ‖y-x‖ ≤ b := by simpa [dist_eq_norm] using hy
    linarith [norm_le_norm_add_norm_sub' y x]
  have h₂ := (convex_closedBall x b).norm_image_sub_le_of_norm_fderiv_le (f := fun y => log (f y)) (fun y _ => (hd y).log (hf y).ne') h₁
    (by simpa [dist_eq_norm] using hη : x-η ∈ Metric.closedBall x b) (by simpa [dist_eq_norm] using hθ : x-θ ∈ Metric.closedBall x b)
  rwa [Real.norm_eq_abs,sub_sub_sub_cancel_left,norm_sub_rev] at h₂

/-- **The envelope of a kernel with a log density of polynomial growth.** -/
theorem envelope (h : LogSmooth ρ f R β) (hR : 0 ≤ R) (hβ : 0 ≤ β) {Θ : Set E} {b : ℝ} (hb : 0 ≤ b) (hΘ : ∀ θ ∈ Θ, ‖θ‖ ≤ b) :
    Envelope ρ f Θ (fun x => f x*exp (-(slope R β b x*b))) (fun x => f x*exp (slope R β b x*b)) (fun x => slope R β b x*(f x*exp (slope R β b x*b))) := by
  have hm : Measurable (slope R β b : E → ℝ) := by unfold slope; fun_prop
  have hf : Measurable f := h.differentiable.continuous.measurable
  have hs := slope_nonneg (E := E) (β := β) hR hb
  have h₀ (x θ : E) (hθ : ‖θ‖ ≤ b) : abs (log (f (x-θ))-log (f x)) ≤ slope R β b x*b := by
    have h₁ :=
        abs_le_slope h.pos h.differentiable h.growth hR hβ (b := b) x hθ (η := 0)
          (by simpa using hb)
    simp only [sub_zero] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hθ (hs x))
  have hup (x θ : E) (hθ : ‖θ‖ ≤ b) : f (x-θ) ≤ f x*exp (slope R β b x*b) := by
    rw [← log_le_log_iff (h.pos _) (mul_pos (h.pos x) (exp_pos _)),log_mul (h.pos x).ne' (exp_pos _).ne',log_exp]
    linarith [(abs_le.mp (h₀ x θ hθ)).2]
  refine ⟨hf,fun x => (h.pos x).le,h.mass,by fun_prop,by fun_prop,by fun_prop,fun x => mul_pos (h.pos x) (exp_pos _),fun x θ hθ => ?_,fun x θ hθ => hup x θ (hΘ θ hθ),fun x => mul_nonneg (hs x) (mul_pos (h.pos x) (exp_pos _)).le,fun x θ hθ η hη => ?_,?_⟩
  · rw [← log_le_log_iff (mul_pos (h.pos x) (exp_pos _)) (h.pos _),log_mul (h.pos x).ne' (exp_pos _).ne',log_exp]
    linarith [(abs_le.mp (h₀ x θ (hΘ θ hθ))).1]
  · have key (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : p-q ≤ p*abs (log p-log q) := by
      have h₁ := add_one_le_exp (log q-log p)
      rw [exp_sub,exp_log hq,exp_log hp,le_div_iff₀ hp] at h₁
      nlinarith [le_abs_self (log p-log q)]
    have h₁ := abs_le_slope h.pos h.differentiable h.growth hR hβ (b := b) x (hΘ θ hθ) (hΘ η hη)
    have h₂ : 0 ≤ slope R β b x*‖θ-η‖ := mul_nonneg (hs x) (norm_nonneg _)
    have h₃ (p : ℝ) (hp : 0 < p) (hu : p ≤ f x*exp (slope R β b x*b)) : p*abs (log (f (x-θ))-log (f (x-η))) ≤ slope R β b x*(f x*exp (slope R β b x*b))*‖θ-η‖ := by
      calc _ ≤ f x*exp (slope R β b x*b)*(slope R β b x*‖θ-η‖) := mul_le_mul hu h₁ (abs_nonneg _) (hp.le.trans hu)
        _ = _ := by ring
    refine abs_le.mpr ⟨?_,?_⟩
    · have h₄ := key _ _ (h.pos (x-η)) (h.pos (x-θ))
      rw [abs_sub_comm] at h₄
      linarith [h₃ _ (h.pos (x-η)) (hup x η (hΘ η hη))]
    · exact (key _ _ (h.pos (x-θ)) (h.pos (x-η))).trans (h₃ _ (h.pos (x-θ)) (hup x θ (hΘ θ hθ)))
  · set A := (3*b+2)*(R*2^β) with hA
    have hA₀ : 0 ≤ A := by positivity
    refine ((h.moments A).const_mul (exp (A*(1+b)^β))).mono' (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h₁ := h.pos x
    set g := slope R β b x with hg
    have h₂ : (f x*exp (g*b)+g*(f x*exp (g*b)))^2/(f x*exp (-(g*b))) = f x*(1+g)^2*exp (3*(g*b)) := by
      have h₃ : exp (3*(g*b)) = exp (g*b)^2/exp (-(g*b)) := by rw [← exp_natCast_mul,← exp_sub]; congr 1; push_cast; ring
      rw [h₃]
      field_simp
    have h₄ : (1+g)^2 ≤ exp (2*g) := by
      rw [two_mul,exp_add,← sq]
      exact pow_le_pow_left₀ (by linarith [hs x]) (by linarith [add_one_le_exp g]) 2
    have h₅ : 2*g+3*(g*b) ≤ A*(1+b)^β+A*‖x‖^β := by
      calc _ = (3*b+2)*g := by ring
        _ ≤ (3*b+2)*(R*2^β*(1+b)^β+R*2^β*‖x‖^β) := mul_le_mul_of_nonneg_left (slope_le hR hβ hb x) (by positivity)
        _ = _ := by rw [hA]; ring
    rw [h₂,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc _ ≤ f x*exp (2*g)*exp (3*(g*b)) := by gcongr
      _ = f x*exp (2*g+3*(g*b)) := by rw [mul_assoc,← exp_add]
      _ ≤ f x*exp (A*(1+b)^β+A*‖x‖^β) := by gcongr
      _ = _ := by rw [exp_add]; ring

end NonparametricBayes.LogSmoothKernel
end

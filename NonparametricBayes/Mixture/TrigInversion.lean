/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Trigonometric polynomials and location mixtures
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 2 and Corollary 1, PDF p. 6–8. The characteristic function of a kernel is not zero near the origin. So every trigonometric polynomial with small frequencies is the mean of a bounded function under the shifted kernel. This replaces the local geometry of finite mixtures that the paper cites, and it needs no smoothness of the kernel.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace NonparametricBayes.TrigInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A character of the space. -/
def wave (ξ θ : E) : ℂ := cexp (⟪θ,ξ⟫*I)

theorem wave_add (ξ θ η : E) : wave ξ (θ+η) = wave ξ θ*wave ξ η := by
  rw [wave,wave,wave,← Complex.exp_add,inner_add_left]
  push_cast
  ring_nf

theorem wave_mul (ξ ζ θ : E) : wave ξ θ*wave ζ θ = wave (ξ+ζ) θ := by
  rw [wave,wave,wave,← Complex.exp_add,inner_add_right]
  push_cast
  ring_nf

theorem wave_norm (ξ θ : E) : ‖wave ξ θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_wave (ξ : E) : Continuous (wave ξ) := by unfold wave; fun_prop

/-- The trigonometric polynomials with frequencies of size at most `r`. -/
def trig (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) : Submodule ℂ (E → ℂ) := Submodule.span ℂ (wave '' Metric.closedBall 0 r)

theorem wave_mem {r : ℝ} {ξ : E} (h : ‖ξ‖ ≤ r) : wave ξ ∈ trig E r := Submodule.subset_span ⟨ξ,by simpa using h,rfl⟩

theorem trig_mono {r s : ℝ} (h : r ≤ s) : trig E r ≤ trig E s := Submodule.span_mono (image_mono (Metric.closedBall_subset_closedBall h))

theorem mem_trig {r s : ℝ} {φ ψ : E → ℂ} (hφ : φ ∈ trig E r) (hψ : ψ ∈ trig E s) :
    φ*ψ ∈ trig E (r+s) := by
  refine Submodule.span_induction₂ (p := fun φ ψ _ _ => φ*ψ ∈ trig E (r+s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ hψ
  · rintro _ _ ⟨ξ,hξ,rfl⟩ ⟨ζ,hζ,rfl⟩
    rw [show wave ξ*wave ζ = wave (ξ+ζ) from funext (wave_mul ξ ζ)]
    exact wave_mem ((norm_add_le _ _).trans (add_le_add (by simpa using hξ) (by simpa using hζ)))
  · intro ψ _
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro φ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro φ φ' ψ _ _ _ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro φ ψ ψ' _ _ _ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro c φ ψ _ _ h₁
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c h₁
  · intro c φ ψ _ _ h₁
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c h₁

theorem const_mem {r : ℝ} (hr : 0 ≤ r) (c : ℂ) : (fun _ : E => c) ∈ trig E r := by
  have h : (fun _ : E => c) = c • wave (0 : E) := funext fun θ => by simp [wave]
  rw [h]
  exact Submodule.smul_mem _ c (wave_mem (by simpa using hr))

/-- The cosine of a shifted linear form. -/
theorem cos_mem {r : ℝ} {ξ : E} (h : ‖ξ‖ ≤ r) (u : ℝ) : (fun θ : E => ((Real.cos (⟪θ,ξ⟫-u) : ℝ) : ℂ)) ∈ trig E r := by
  have h₁ : (fun θ : E => ((Real.cos (⟪θ,ξ⟫-u) : ℝ) : ℂ)) = (cexp (-u*I)/2) • wave ξ+(cexp (u*I)/2) • wave (-ξ) := funext fun θ => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wave,inner_neg_right]
    rw [Complex.ofReal_cos,Complex.cos,div_mul_eq_mul_div,div_mul_eq_mul_div,← Complex.exp_add,← Complex.exp_add,← add_div]
    push_cast
    ring_nf
  rw [h₁]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (wave_mem h)) (Submodule.smul_mem _ _ (wave_mem (by rwa [norm_neg])))

/-- The sine of a shifted linear form. -/
theorem sin_mem {r : ℝ} {ξ : E} (h : ‖ξ‖ ≤ r) (u : ℝ) : (fun θ : E => ((Real.sin (⟪θ,ξ⟫-u) : ℝ) : ℂ)) ∈ trig E r := by
  have h₁ := cos_mem h (u+Real.pi/2)
  simpa only [← sub_sub,Real.cos_sub_pi_div_two] using h₁

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- **Inversion.** A trigonometric polynomial with small frequencies is the mean of a bounded continuous function under the shifted kernel. -/
theorem exists_estimate {μ : Measure E} [IsProbabilityMeasure μ] {r : ℝ} (hμ : ∀ ξ : E, ‖ξ‖ ≤ r → charFun μ ξ ≠ 0) {φ : E → ℂ} (hφ : φ ∈ trig E r) :
    ∃ T : E → ℂ, Continuous T ∧ (∃ B, ∀ x, ‖T x‖ ≤ B) ∧ ∀ θ, ∫ x, T (θ+x) ∂μ = φ θ := by
  induction hφ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨ξ,hξ,rfl⟩ := h
    have h₀ := hμ ξ (by simpa using hξ)
    refine ⟨fun x => (charFun μ ξ)⁻¹*wave ξ x,continuous_const.mul (continuous_wave ξ),⟨‖(charFun μ ξ)⁻¹‖,fun x => by rw [norm_mul,wave_norm,mul_one]⟩,fun θ => ?_⟩
    simp only [wave_add]
    rw [integral_const_mul,integral_const_mul,show ∫ x, wave ξ x ∂μ = charFun μ ξ from (charFun_apply ξ).symm,mul_left_comm,inv_mul_cancel₀ h₀,mul_one]
  | zero => exact ⟨0,continuous_zero,⟨0,by simp⟩,by simp⟩
  | add φ ψ _ _ h₁ h₂ =>
    obtain ⟨T,hT,⟨B,hB⟩,h₁⟩ := h₁
    obtain ⟨U,hU,⟨C,hC⟩,h₂⟩ := h₂
    have hi {T : E → ℂ} (hT : Continuous T) {B : ℝ} (hB : ∀ x, ‖T x‖ ≤ B) (θ : E) : Integrable (fun x => T (θ+x)) μ :=
      Integrable.of_bound (hT.comp (continuous_const.add continuous_id)).aestronglyMeasurable B (ae_of_all _ fun x => hB _)
    refine ⟨T+U,hT.add hU,⟨B+C,fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hC x))⟩,fun θ => ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (hi hT hB θ) (hi hU hC θ),h₁,h₂]
  | smul c φ _ h₁ =>
    obtain ⟨T,hT,⟨B,hB⟩,h₁⟩ := h₁
    refine ⟨c • T,hT.const_smul c,⟨‖c‖*B,fun x => ?_⟩,fun θ => ?_⟩
    · rw [Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg c)
    · simp only [Pi.smul_apply]
      rw [integral_smul,h₁]

/-- The characteristic function is not zero near the origin. -/
theorem exists_charFun_ne_zero (μ : Measure E) [IsProbabilityMeasure μ] : ∃ r : ℝ, 0 < r ∧ ∀ ξ : E,
    ‖ξ‖ ≤ r → charFun μ ξ ≠ 0 := by
  have h : ∀ᶠ ξ in 𝓝 (0 : E), charFun μ ξ ≠ 0 := (continuous_charFun.tendsto 0).eventually_ne (by simp)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r/2,by positivity,fun ξ hξ => h (by rw [dist_zero_right]; linarith)⟩

omit [SecondCountableTopology E] in
/-- A real function with small frequencies has a real bounded estimate. The mean under a mixture is the mean of the function under the mixing measure. -/
theorem exists_real_estimate {μ : Measure E} [IsProbabilityMeasure μ] {r : ℝ} (hμ : ∀ ξ : E, ‖ξ‖ ≤ r → charFun μ ξ ≠ 0) {φ : E → ℝ} (hφ : (fun θ => (φ θ : ℂ)) ∈ trig E r) :
    ∃ T : E → ℝ, Continuous T ∧ (∃ B, ∀ x, abs (T x) ≤ B) ∧ ∀ θ, ∫ x, T (θ+x) ∂μ = φ θ := by
  obtain ⟨T,hT,⟨B,hB⟩,h⟩ := exists_estimate hμ hφ
  refine ⟨fun x => (T x).re,Complex.continuous_re.comp hT,⟨B,fun x => (Complex.abs_re_le_norm _).trans (hB x)⟩,fun θ => ?_⟩
  have hi : Integrable (fun x => T (θ+x)) μ := Integrable.of_bound (hT.comp (continuous_const.add continuous_id)).aestronglyMeasurable B (ae_of_all _ fun x => hB _)
  have h₁ : ∫ x, (T (θ+x)).re ∂μ = (∫ x, T (θ+x) ∂μ).re := integral_re hi
  rw [h₁,h,Complex.ofReal_re]

end NonparametricBayes.TrigInversion
end

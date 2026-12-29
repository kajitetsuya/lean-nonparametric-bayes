/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceTight

/-! # Means from exponential transforms
Giordano and Kekkonen, arXiv:1811.04058v4, Corollary 3, PDF p. 5 and supplement pp. 33–34. Convergence of the exponential transforms to those of a centered normal law forces the means to converge to zero. The proof uses only the tangent line of the exponential, so it needs neither a coupling nor a subsequence. Any filter is allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.FractionalPosterior

variable {I : Type*} {l : Filter I} {P : I → ProbabilityMeasure ℝ} {v : ℝ≥0}

theorem integrable_of_transforms {P : ProbabilityMeasure ℝ} {s : ℝ} (hs : 0 < s)
    (h₁ : laplace P s ≠ ∞) (h₂ : laplace P (-s) ≠ ∞) :
    Integrable (fun x : ℝ => x) (P : Measure ℝ) := by
  refine (((integrable_laplace h₁).add (integrable_laplace h₂)).div_const s).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Pi.add_apply,le_div_iff₀ hs,norm_eq_abs]
  have h₃ := add_one_le_exp (s*x)
  have h₄ := add_one_le_exp (-s*x)
  have h₅ := exp_pos (s*x)
  have h₆ := exp_pos (-s*x)
  rcases abs_cases x with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> nlinarith

theorem mean_le_transform {P : ProbabilityMeasure ℝ} {s : ℝ} (h : laplace P s ≠ ∞)
    (hi : Integrable (fun x : ℝ => x) (P : Measure ℝ)) :
    s*∫ x, x ∂(P : Measure ℝ) ≤ (laplace P s).toReal-1 := by
  have h₁ : (laplace P s).toReal = ∫ x, exp (s*x) ∂(P : Measure ℝ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (exp_pos _).le) (by fun_prop)]
    rfl
  have h₂ := integral_mono ((hi.const_mul s).add (integrable_const (1:ℝ))) (integrable_laplace h)
    fun x => add_one_le_exp (s*x)
  simp only [Pi.add_apply] at h₂
  rw [integral_add (hi.const_mul s) (integrable_const _),integral_const_mul] at h₂
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at h₂
  rw [h₁]
  linarith

/-- The means tend to zero when the transforms tend to those of a centered normal law. -/
theorem eventually_integrable_and_tendsto_integral
    (h : ∀ t, Tendsto (fun i => laplace (P i) t) l (𝓝 (ENNReal.ofReal (exp ((v:ℝ)*t^2/2))))) :
    (∀ᶠ i in l, Integrable (fun x : ℝ => x) (P i : Measure ℝ)) ∧
    Tendsto (fun i => ∫ x, x ∂(P i : Measure ℝ)) l (𝓝 0) := by
  have hf (t : ℝ) : ∀ᶠ i in l, laplace (P i) t ≠ ∞ :=
    ((h t).eventually (gt_mem_nhds ENNReal.ofReal_lt_top)).mono fun i hi => hi.ne
  have hi : ∀ᶠ i in l, Integrable (fun x : ℝ => x) (P i : Measure ℝ) := by
    filter_upwards [hf 1,hf (-1)] with i h₁ h₂ using integrable_of_transforms one_pos h₁ h₂
  refine ⟨hi,?_⟩
  have hr (t : ℝ) : Tendsto (fun i => (laplace (P i) t).toReal-1) l (𝓝 (exp ((v:ℝ)*t^2/2)-1)) := by
    have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (h t)
    rw [ENNReal.toReal_ofReal (exp_pos _).le] at this
    exact this.sub_const 1
  have hd : Tendsto (fun s : ℝ => (exp ((v:ℝ)*s^2/2)-1)/s) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : HasDerivAt (fun s : ℝ => exp ((v:ℝ)*s^2/2)) 0 0 := by
      have := ((((hasDerivAt_id (0:ℝ)).pow 2).const_mul (v:ℝ)).div_const 2).exp
      simpa using this
    have h₂ := h₁.tendsto_slope_zero_right
    refine h₂.congr fun s => ?_
    simp [div_eq_inv_mul]
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨s,h₁,hs⟩ := ((hd.eventually (gt_mem_nhds (neg_pos.mpr ha))).and self_mem_nhdsWithin).exists
    have hs' : 0 < s := hs
    rw [div_lt_iff₀ hs'] at h₁
    have h₂ := (hr (-s)).eventually (gt_mem_nhds (by rwa [neg_sq]))
    filter_upwards [hi,hf (-s),h₂] with i h₃ h₄ h₅
    have := mean_le_transform h₄ h₃
    nlinarith
  · obtain ⟨s,h₁,hs⟩ := ((hd.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have hs' : 0 < s := hs
    rw [div_lt_iff₀ hs'] at h₁
    have h₂ := (hr s).eventually (gt_mem_nhds h₁)
    filter_upwards [hi,hf s,h₂] with i h₃ h₄ h₅
    have := mean_le_transform h₄ h₃
    nlinarith

/-- Recentering by a vanishing sequence keeps the normal limit. -/
theorem tendsto_lintegral_expo {c : I → ℝ}
    (h : ∀ t, Tendsto (fun i => laplace (P i) t) l (𝓝 (ENNReal.ofReal (exp ((v:ℝ)*t^2/2)))))
    (hc : Tendsto c l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => ∫⁻ x, expo t (x-c i) ∂(P i : Measure ℝ)) l
      (𝓝 (ENNReal.ofReal (exp ((v:ℝ)*t^2/2)))) := by
  have h₁ : Tendsto (fun i => ENNReal.ofReal (exp (-(t*c i)))) l (𝓝 1) := by
    have := ENNReal.tendsto_ofReal (hc.const_mul t).neg.rexp
    simpa using this
  have h₂ := ENNReal.Tendsto.mul h₁ (Or.inr ENNReal.ofReal_ne_top) (h t) (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at h₂
  refine h₂.congr fun i => ?_
  rw [laplace,← lintegral_const_mul _ (expo_measurable t)]
  refine lintegral_congr fun x => ?_
  rw [expo,expo,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

end NonparametricBayes.FractionalPosterior

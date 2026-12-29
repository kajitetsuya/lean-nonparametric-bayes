/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SteinNormal

/-! # Stein's method with a smooth cutoff
Rosa (2026), arXiv:2609.37939v1, Lemma 1, PDF p. 7–8, without a differentiable structure. A probability measure satisfies an identity for integration by parts, after multiplication by a cutoff. Then the law of a random variable is close to a normal law. The bound is not asymptotic. It holds for every continuous function that is bounded by one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.SteinBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An identity for integration by parts with a cutoff. The function `Z` is the scaled functional, `a` is its derivative along the scaled vector field, `d` is the scaled divergence, and `c` is the derivative of the cutoff along the scaled vector field. -/
structure Identity (μ : Measure Ω) (Z χ a d c : Ω → ℝ) : Prop where
  measurable : Measurable Z
  cutoff_measurable : Measurable χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  slope : Integrable (fun x => χ x*a x) μ
  center : Integrable (fun x => χ x*(Z x+d x)) μ
  value : Integrable (fun x => χ x*Z x) μ
  boundary : Integrable c μ
  parts : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → Continuous f' → (∃ B, ∀ x, abs (f x) ≤ B) → (∃ B, ∀ x, abs (f' x) ≤ B) → ∫ x, (χ x*(f' (Z x)*a x+f (Z x)*d x)+f (Z x)*c x) ∂μ = 0

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Z χ a d c : Ω → ℝ} {σ : ℝ}

theorem Identity.cutoff_integrable (h : Identity μ Z χ a d c) : Integrable χ μ :=
  Integrable.of_bound h.cutoff_measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]; exact h.le_one x)

/-- The bound for the part of the measure in the cutoff. -/
theorem Identity.localized_le (h : Identity μ Z χ a d c) (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hb : ∀ x, abs (φ x) ≤ 1) :
    abs (∫ x, χ x*(φ (Z x)-∫ y, φ y ∂gaussianReal 0 (Real.toNNReal (σ^2))) ∂μ) ≤
      (σ^2)⁻¹*(4*∫ x, χ x*abs (σ^2-a x) ∂μ+σ*√(2*Real.pi)*∫ x, χ x*abs (Z x+d x) ∂μ+σ*√(2*Real.pi)*∫ x, abs (c x) ∂μ) := by
  obtain ⟨f,f',hf,hc,h₁,h₂,h₃⟩ := SteinNormal.exists_solution hσ hφ hb
  set m := ∫ y, φ y ∂gaussianReal 0 (Real.toNNReal (σ^2))
  have hσ' : 0 < σ^2 := by positivity
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have mf : Measurable fun x => f (Z x) := hfc.measurable.comp h.measurable
  have mf' : Measurable fun x => f' (Z x) := hc.measurable.comp h.measurable
  have i₀ : Integrable (fun x => χ x*(σ^2-a x)) μ := ((h.cutoff_integrable.mul_const (σ^2)).sub h.slope).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
  have i₁ : Integrable (fun x => χ x*(σ^2-a x)*f' (Z x)) μ := i₀.mul_bdd (c := 4) mf'.aestronglyMeasurable (ae_of_all _ fun x => h₂ _)
  have i₂ : Integrable (fun x => χ x*(Z x+d x)*f (Z x)) μ := h.center.mul_bdd (c := σ*√(2*Real.pi)) mf.aestronglyMeasurable (ae_of_all _ fun x => h₁ _)
  have i₃ : Integrable (fun x => c x*f (Z x)) μ := h.boundary.mul_bdd (c := σ*√(2*Real.pi)) mf.aestronglyMeasurable (ae_of_all _ fun x => h₁ _)
  have i₄ : Integrable (fun x => χ x*(f' (Z x)*a x+f (Z x)*d x)+f (Z x)*c x) μ := by
    have j₁ : Integrable (fun x => χ x*a x*f' (Z x)) μ := h.slope.mul_bdd (c := 4) mf'.aestronglyMeasurable (ae_of_all _ fun x => h₂ _)
    have j₂ : Integrable (fun x => χ x*Z x*f (Z x)) μ := h.value.mul_bdd (c := σ*√(2*Real.pi)) mf.aestronglyMeasurable (ae_of_all _ fun x => h₁ _)
    exact ((j₁.add (i₂.sub j₂)).add i₃).congr (ae_of_all _ fun x => by simp only [Pi.add_apply,Pi.sub_apply]; ring)
  have k : ∫ x, χ x*(φ (Z x)-m) ∂μ = (σ^2)⁻¹*(∫ x, χ x*(σ^2-a x)*f' (Z x) ∂μ-∫ x, χ x*(Z x+d x)*f (Z x) ∂μ-∫ x, c x*f (Z x) ∂μ) := by
    have h₄ := h.parts f f' hf hc ⟨_,h₁⟩ ⟨_,h₂⟩
    have i₅ : Integrable (fun x => χ x*(σ^2-a x)*f' (Z x)-χ x*(Z x+d x)*f (Z x)) μ := i₁.sub i₂
    have i₆ : Integrable (fun x => χ x*(σ^2-a x)*f' (Z x)-χ x*(Z x+d x)*f (Z x)-c x*f (Z x)) μ := i₅.sub i₃
    rw [← integral_sub i₁ i₂,← integral_sub i₅ i₃,← add_zero (∫ x, (χ x*(σ^2-a x)*f' (Z x)-χ x*(Z x+d x)*f (Z x)-c x*f (Z x)) ∂μ),← h₄,← integral_add i₆ i₄,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₅ := h₃ (Z x)
    have h₆ : φ (Z x)-m = (σ^2)⁻¹*(σ^2*f' (Z x)-Z x*f (Z x)) := by rw [h₅,inv_mul_cancel_left₀ hσ'.ne']
    simp only
    rw [h₆]
    ring
  rw [k,abs_mul,abs_of_pos (inv_pos.mpr hσ')]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hσ').le
  have b₁ : abs (∫ x, χ x*(σ^2-a x)*f' (Z x) ∂μ) ≤ 4*∫ x, χ x*abs (σ^2-a x) ∂μ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono i₁.norm ((i₀.abs.const_mul 4).congr (ae_of_all _ fun x => by simp only [abs_mul,abs_of_nonneg (h.nonneg x)])) fun x => ?_)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg x)]
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (h₂ _) (mul_nonneg (h.nonneg x) (abs_nonneg _))
  have b₂ : abs (∫ x, χ x*(Z x+d x)*f (Z x) ∂μ) ≤ σ*√(2*Real.pi)*∫ x, χ x*abs (Z x+d x) ∂μ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono i₂.norm ((h.center.abs.const_mul (σ*√(2*Real.pi))).congr (ae_of_all _ fun x => by simp only [abs_mul,abs_of_nonneg (h.nonneg x)])) fun x => ?_)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg x)]
    rw [mul_comm (σ*_)]
    exact mul_le_mul_of_nonneg_left (h₁ _) (mul_nonneg (h.nonneg x) (abs_nonneg _))
  have b₃ : abs (∫ x, c x*f (Z x) ∂μ) ≤ σ*√(2*Real.pi)*∫ x, abs (c x) ∂μ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono i₃.norm (h.boundary.abs.const_mul _) fun x => ?_)
    simp only [Real.norm_eq_abs,abs_mul]
    rw [mul_comm (σ*_)]
    exact mul_le_mul_of_nonneg_left (h₁ _) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b₁ b₂)) b₃)

/-- **The localized Stein bound.** The distance to the normal law for a continuous function that is bounded by one. -/
theorem Identity.bound_le (h : Identity μ Z χ a d c) (hσ : 0 < σ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hb : ∀ x, abs (φ x) ≤ 1) :
    abs (∫ x, φ (Z x) ∂μ-∫ y, φ y ∂gaussianReal 0 (Real.toNNReal (σ^2))) ≤
      σ⁻¹*√(2*Real.pi)*∫ x, χ x*abs (Z x+d x) ∂μ+4*(σ^2)⁻¹*∫ x, χ x*abs (σ^2-a x) ∂μ+σ⁻¹*√(2*Real.pi)*∫ x, abs (c x) ∂μ+2*(1-∫ x, χ x ∂μ) := by
  have h₁ := h.localized_le hσ hφ hb
  set m := ∫ y, φ y ∂gaussianReal 0 (Real.toNNReal (σ^2)) with hm
  have hm₁ : abs m ≤ 1 := by
    have h₂ := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 (Real.toNNReal (σ^2))) (f := φ) (C := 1) (ae_of_all _ hb)
    simpa using h₂
  have mφ : Measurable fun x => φ (Z x) := hφ.measurable.comp h.measurable
  have i₁ : Integrable (fun x => φ (Z x)-m) μ := (Integrable.of_bound mφ.aestronglyMeasurable 1 (ae_of_all _ fun x => hb _)).sub (integrable_const m)
  have hB (x : Ω) : abs (φ (Z x)-m) ≤ 2 := (abs_sub _ _).trans (by linarith [hb (Z x)])
  have i₂ : Integrable (fun x => χ x*(φ (Z x)-m)) μ := h.cutoff_integrable.mul_bdd (c := 2) i₁.aestronglyMeasurable (ae_of_all _ hB)
  have i₃ : Integrable (fun x => (1-χ x)*(φ (Z x)-m)) μ := ((integrable_const 1).sub h.cutoff_integrable).mul_bdd (c := 2) i₁.aestronglyMeasurable (ae_of_all _ hB)
  have h₂ : ∫ x, φ (Z x) ∂μ-m = ∫ x, χ x*(φ (Z x)-m) ∂μ+∫ x, (1-χ x)*(φ (Z x)-m) ∂μ := by
    rw [← integral_add i₂ i₃]
    have h₃ : ∫ x, (φ (Z x)-m) ∂μ = ∫ x, φ (Z x) ∂μ-m := by
      rw [integral_sub (Integrable.of_bound mφ.aestronglyMeasurable 1 (ae_of_all _ fun x => hb _)) (integrable_const m)]
      simp
    rw [← h₃]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h₄ : abs (∫ x, (1-χ x)*(φ (Z x)-m) ∂μ) ≤ 2*(1-∫ x, χ x ∂μ) := by
    have h₅ : ∫ x, 2*(1-χ x) ∂μ = 2*(1-∫ x, χ x ∂μ) := by
      rw [integral_const_mul,integral_sub (integrable_const 1) h.cutoff_integrable]
      simp
    rw [← h₅]
    refine (norm_integral_le_integral_norm _).trans (integral_mono i₃.norm (((integrable_const 1).sub h.cutoff_integrable).const_mul 2) fun x => ?_)
    have h₆ : 0 ≤ 1-χ x := by linarith [h.le_one x]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg h₆,Pi.sub_apply]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hB x) h₆
  rw [h₂]
  refine (abs_add_le _ _).trans (add_le_add (h₁.trans (le_of_eq ?_)) h₄)
  field_simp
  ring

end NonparametricBayes.SteinBound
end

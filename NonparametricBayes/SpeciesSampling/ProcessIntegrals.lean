/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SpeciesMoments

/-! # Second moments of integrals under a Pitman–Yor process
GV (2017), Proposition 14.34, p. 467. The integral of a square integrable function under a Pitman–Yor process is square integrable. The mean and the mean of the product of two integrals are given for real functions. They are used for GV, Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes.SpeciesSampling

open BridgeLimit (atMeasure measurable_atMeasure)

variable {S : Type*} [MeasurableSpace S] (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G]

/-- One draw from the process has the center measure as its law. -/
theorem process_draw_eq : sampleOnce S ∘ₘ s.law G = G := by
  ext A hA
  rw [Measure.bind_apply hA (sampleOnce S).measurable.aemeasurable]
  have h :=
      lintegral_speciesLaw_eq_lintegral (pitmanYorWeights_swapInvariant s) (ae_tsum_eq_one s) G
        (g := A.indicator 1) (measurable_one.indicator hA)
  rw [← law_eq_speciesLaw,lintegral_indicator_one hA] at h
  rw [← h]
  refine lintegral_congr fun P => ?_
  rw [lintegral_indicator_one hA]
  rfl

variable {f g : S → ℝ}

theorem process_integrable (hf : Integrable f G) : ∀ᵐ P : ProbabilityMeasure S ∂s.law G, Integrable f (P : Measure S) := by
  have h : Integrable f (sampleOnce S ∘ₘ s.law G) := by rwa [process_draw_eq]
  exact Measure.ae_integrable_of_integrable_comp h

/-- The mean of an integral. -/
theorem process_mean_eq (hf : Integrable f G) : ∫ P, atMeasure f P ∂s.law G = ∫ x, f x ∂G := by
  have h : Integrable f (sampleOnce S ∘ₘ s.law G) := by rwa [process_draw_eq]
  rw [Measure.comp_eq_comp_const_apply] at h
  have h₁ := Kernel.integral_comp h
  rw [← Measure.comp_eq_comp_const_apply,process_draw_eq] at h₁
  exact h₁.symm

theorem process_memLp (hf : Measurable f) (hf₂ : MemLp f 2 G) : MemLp (atMeasure f) 2 (s.law G) := by
  have h := (pitmanYor_variance s G hf hf₂).2.1
  have h₁ : MemLp (fun P => atMeasure f P-∫ x, f x ∂G) 2 (s.law G) := (memLp_two_iff_integrable_sq ((measurable_atMeasure hf).sub_const _).aestronglyMeasurable).mpr h
  have h₂ := h₁.add (memLp_const (∫ x, f x ∂G))
  refine h₂.congr_norm (measurable_atMeasure hf).aestronglyMeasurable (ae_of_all _ fun P => ?_)
  simp

/-- The mean square of a centered variable. -/
theorem integral_centered_square (μ : Measure S) [IsProbabilityMeasure μ] {u : S → ℝ} (hu : MemLp u 2 μ) (c : ℝ) (hc : ∫ x, u x ∂μ = c) : ∫ x, (u x-c)^2 ∂μ = ∫ x, u x^2 ∂μ-c^2 := by
  have h₁ (x : S) : (u x-c)^2 = u x^2-2*c*u x+c^2 := by ring
  simp only [h₁]
  have h₂ : Integrable (fun x => u x^2-2*c*u x) μ := hu.integrable_sq.sub ((hu.integrable one_le_two).const_mul _)
  rw [integral_add h₂ (integrable_const _),integral_sub hu.integrable_sq ((hu.integrable one_le_two).const_mul _),integral_const_mul,hc]
  simp
  ring

theorem integral_square_sum (μ : Measure S) {u v : S → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : ∫ x, (u x+v x)^2 ∂μ = ∫ x, u x^2 ∂μ+2*∫ x, u x*v x ∂μ+∫ x, v x^2 ∂μ := by
  have h₄ (x : S) : (u x+v x)^2 = u x^2+2*(u x*v x)+v x^2 := by ring
  simp only [h₄]
  have h₅ : Integrable (fun x => u x*v x) μ := hu.integrable_mul hv
  have h₆ : Integrable (fun x => u x^2+2*(u x*v x)) μ := hu.integrable_sq.add (h₅.const_mul 2)
  rw [integral_add h₆ hv.integrable_sq,integral_add hu.integrable_sq (h₅.const_mul 2),integral_const_mul]

theorem process_square_eq (hf : Measurable f) (hf₂ : MemLp f 2 G) :
    ∫ P, atMeasure f P^2 ∂s.law G = (1-s.discount)/(s.concentration+1)*∫ x, f x^2 ∂G+(s.concentration+s.discount)/(s.concentration+1)*(∫ x, f x ∂G)^2 := by
  have hi : Integrable f G := hf₂.integrable one_le_two
  have hm := process_memLp s G hf hf₂
  have h := (pitmanYor_variance s G hf hf₂).2.2
  rw [integral_centered_square _ hm _ (process_mean_eq s G hi),integral_centered_square _ hf₂ _ rfl]
      at h
  have h₁ : s.concentration+1 ≠ 0 := (concentration_pos s).ne'
  have h₂ : ∫ P, atMeasure f P^2 ∂s.law G = (1-s.discount)/(s.concentration+1)*(∫ x, f x^2 ∂G-(∫ x, f x ∂G)^2)+(∫ x, f x ∂G)^2 := by linarith
  rw [h₂]
  field_simp
  ring

/-- The mean of the product of two integrals. -/
theorem process_cross_eq (hf : Measurable f) (hf₂ : MemLp f 2 G) (hg : Measurable g)
    (hg₂ : MemLp g 2 G) :
    ∫ P, atMeasure f P*atMeasure g P ∂s.law G = (1-s.discount)/(s.concentration+1)*∫ x, f x*g x ∂G+(s.concentration+s.discount)/(s.concentration+1)*((∫ x, f x ∂G)*∫ x, g x ∂G) := by
  have hi : Integrable f G := hf₂.integrable one_le_two
  have hi' : Integrable g G := hg₂.integrable one_le_two
  have h₁ := process_square_eq s G (hf.add hg) (hf₂.add hg₂)
  have h₂ := process_square_eq s G hf hf₂
  have h₃ := process_square_eq s G hg hg₂
  have hm := process_memLp s G hf hf₂
  have hm' := process_memLp s G hg hg₂

  have h₄ : ∫ P, atMeasure (f+g) P^2 ∂s.law G = ∫ P, (atMeasure f P+atMeasure g P)^2 ∂s.law G := by
    refine integral_congr_ae ?_
    filter_upwards [process_integrable s G hi,process_integrable s G hi'] with P hP hP'
    exact congrArg (·^2) (integral_add hP hP')
  have h₅ : ∫ x, (f+g) x ∂G = ∫ x, f x ∂G+∫ x, g x ∂G := integral_add hi hi'
  have h₆ : ∫ x, (f+g) x^2 ∂G = ∫ x, f x^2 ∂G+2*∫ x, f x*g x ∂G+∫ x, g x^2 ∂G := integral_square_sum G hf₂ hg₂
  rw [h₄,integral_square_sum _ hm hm',h₅,h₆,h₂,h₃] at h₁
  linear_combination h₁/2

end NonparametricBayes.SpeciesSampling

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FrameComparison

/-! # Transfer to population loss by approximating the difference
Rosa, arXiv:2512.20503v1, Theorem 3, p. 13. Only a single approximating predictor is
required. Residual control under the actual design can differ
from control on the realized sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι X : Type*} [Fintype ι]

theorem form_eq_trace_outerRow (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    form A v = trace (A * outerRow v) := by
  rw [form,outerRow,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f : X → ι → ℝ} {R : ℝ}

theorem prediction_mean (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ⬝ᵥ f x ≤ R)
    (v : ι → ℝ) :
    Integrable (fun x => (f x ⬝ᵥ v)^2) P ∧
    (∫ x, (f x ⬝ᵥ v)^2 ∂P) = form (population P f) v := by
  have he (i j) : Integrable (fun x => (outerRow ∘ f) x i j) P :=
    integrable_compact_stat (isCompact_univ_pi (fun _ => isCompact_Icc)) hf
      (hb.mono fun _ h => row_compact_mem_pi h) (outer_continuous.matrix_elem i j)
  have h := integrable_trace_and_integral_trace_eq_trace_average he (outerRow v)
  simp only [← form_eq_trace_outerRow,Function.comp_apply,form_eq_sq_dotProduct] at h
  exact h

theorem residual_square_le {a b δ : ℝ} (h : |a-b| ≤ δ) : a^2 ≤ 2*b^2+2*δ^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith [sq_nonneg (a-2*b)]

/-- The sum of the squares of `g` over the sample. -/
def empiricalLoss {n : ℕ} (x : Fin n → X) (g : X → ℝ) := ∑ i, (g (x i))^2

omit [MeasurableSpace X] in
theorem energy_le {n : ℕ} {x : Fin n → X} {g : X → ℝ} {v : ι → ℝ}
    {δ : ℝ} (h : ∀ i, |g (x i)-f (x i) ⬝ᵥ v| ≤ δ) :
    energy f x v ≤ 2*empiricalLoss x g+2*n*δ^2 := by
  calc
    _ ≤ ∑ i, (2*g (x i)^2+2*δ^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact residual_square_le ((abs_sub_comm _ _).trans_le (h i))
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,empiricalLoss]
      ring

theorem population_proxy_le {g : X → ℝ} {v : ι → ℝ}
    (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ⬝ᵥ f x ≤ R)
    (hg : Integrable (fun x => (g x)^2) P)
    {δ : ℝ} (h : ∀ᵐ x ∂P, |g x-f x ⬝ᵥ v| ≤ δ) :
    (∫ x, (g x)^2 ∂P) ≤ 2*form (population P f) v+2*δ^2 := by
  obtain ⟨hi,he⟩ := prediction_mean hf hb v
  have ht := integral_mono_ae hg ((hi.const_mul 2).add (integrable_const (2*δ^2)))
    (h.mono fun _ hx => residual_square_le hx)
  simp only [Pi.add_apply] at ht
  rwa [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,he,
    integral_const,probReal_univ,one_smul] at ht

end NonparametricBayes.EmpiricalGram

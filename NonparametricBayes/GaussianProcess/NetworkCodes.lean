/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SeparateRisk
public import NonparametricBayes.Series.CoefficientCells

/-! # Covers assembled from graph cells and neuron nets
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 2, proof pp. 33–36. Both the graph cell and the
component budgets may be nonuniform. Outer centers need not be
admissible networks or even measurable functions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open RegressionTree

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    {C : ∀ j, I j → Type*} [∀ j i, Fintype (C j i)]

theorem card_sigma_le_exp_add {b : ∀ j, I j → ℝ} {H L : ℝ}
    (hj : (Fintype.card J:ℝ) ≤ exp H)
    (hi : ∀ j i, (Fintype.card (C j i):ℝ) ≤ exp (b j i))
    (hs : ∀ j, ∑ i, b j i ≤ L) :
    (Fintype.card (Σ j, (∀ i, C j i)):ℝ) ≤ exp (H+L) := by
  rw [Fintype.card_sigma,Nat.cast_sum,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (exp_pos L).le)
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.card_pi,Nat.cast_prod]
  refine le_trans ?_ (exp_le_exp.mpr (hs j))
  rw [exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hi j i)

variable {Θ X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {q : Θ → X → ℝ} {S : Set Θ} {w H : ℝ}

theorem designError_le_sq {f g : X → ℝ} {δ : ℝ} (h : ∀ᵐ x ∂G, |f x-g x| ≤ δ) :
    designError G f g ≤ δ^2 := by
  unfold designError
  by_cases hi : Integrable (fun x => (f x-g x)^2) G
  · have he := integral_mono_ae hi (integrable_const (δ^2))
      (h.mono fun x hx => show (f x-g x)^2 ≤ δ^2 by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
    simpa using he
  rw [integral_undef hi]
  positivity

theorem hasCells_populationGap {δ : ℝ} (centers : J → X → ℝ)
    (hc : (Fintype.card J:ℝ) ≤ exp H)
    (hf : ∀ θ ∈ S, ∃ j, ∀ᵐ x ∂G, |q θ x-centers j x| ≤ δ)
    (hr : (2*δ)^2 ≤ w) :
    HasCells S (populationGap G q (fun _ => 1)) (1^2*w) H := by
  refine hasCells_cells_of_finite_index (fun j => {θ | ∀ᵐ x ∂G, |q θ x-centers j x| ≤ δ}) hc hf ?_
  intro j θ hθ η hη
  simp only [populationGap,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,one_pow,one_mul]
  refine le_trans (designError_le_sq ?_) hr
  filter_upwards [hθ,hη] with x hx hy
  linarith [abs_sub_le (q θ x) (centers j x) (q η x),abs_sub_comm (centers j x) (q η x)]

end NonparametricBayes.DeepGaussianProcess

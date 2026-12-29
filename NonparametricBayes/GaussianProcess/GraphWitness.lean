/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NetworkApproximation

/-! # One local graph block pays for both posterior bounds
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorems 1 and 2. Use only an integrated joint probability.
A graph atom, the smoothness rectangle, a conditional component
product, and the penalty are charged separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

variable {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X] {B : Set Λ}
    {γ : Measure Λ} [IsProbabilityMeasure γ] {κ : Kernel Λ X} [IsMarkovKernel κ]
    {W : Set (Λ × X)} {n : ℕ} {e D : Λ → ℝ}
    {a b Q L ε C d : ℝ}

theorem ofReal_le_measure_compProd_and_add_le_sq (hw : MeasurableSet W) (hb : MeasurableSet B)
    (hγ : ENNReal.ofReal (exp (-a)) ≤ γ B)
    (hκ : ∀ i ∈ B, ENNReal.ofReal (exp (-(L*(n*ε^2)))) ≤ κ i (Prod.mk i ⁻¹' W))
    (hW : ∀ z ∈ W, z.1 ∈ B)
    (he : ∀ i ∈ B, |e i| ≤ Q*ε) (hd : ∀ i ∈ B, D i ≤ d)
    (ha : a + exp (exp d) ≤ b*(n*ε^2)) (hc : b+L+Q^2 ≤ C) :
    ENNReal.ofReal (exp (-(a+L*(n*ε^2)))) ≤ (γ ⊗ₘ κ) W ∧
      ∀ z ∈ W, a+L*(n*ε^2) + cost n (e ∘ Prod.fst) (D ∘ Prod.fst) z ≤ n*(C*ε^2) := by
  refine ⟨ofReal_le_measure_compProd hw hb hγ hκ,?_⟩
  intro z hz
  have hi := hW z hz
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (he _ hi) 2
  rw [sq_abs,mul_pow] at h₁
  have h₂ := exp_le_exp.mpr (exp_le_exp.mpr (hd _ hi))
  unfold cost
  simp only [Function.comp_apply]
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ n*ε^2)]

omit [MeasurableSpace X] in
theorem exists_expected_cells {Z : Type*} {S : Set Z} {f : Z → X → ℝ}
    {δ w : ℝ} (hδ : 0 ≤ δ) (hw : (4*δ)^2 ≤ w)
    (h : ∀ F : Finset Z, (F : Set Z) ⊆ S →
      ∃ T : Finset (X → ℝ), (T.card:ℝ) ≤ exp (n*w) ∧
      ∀ θ ∈ F, ∃ g ∈ T, ∀ x, |f θ x-g x| ≤ δ) :
    ∃ N : ℕ, (N:ℝ) ≤ exp (n*w) ∧ ∃ g : Fin N → X → ℝ,
      (∀ θ ∈ S, ∃ j, ∀ x, |f θ x-g j x| ≤ 2*δ) ∧ (2*(2*δ))^2 ≤ w := by
  obtain ⟨N,hN,g,hg⟩ := exists_usable_cover hδ h
  exact ⟨N,hN,g,hg,by rwa [show (2:ℝ)*(2*δ) = 4*δ by ring]⟩

end NonparametricBayes.DeepGaussianProcess

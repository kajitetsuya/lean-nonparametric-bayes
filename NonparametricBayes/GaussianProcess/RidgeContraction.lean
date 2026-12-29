/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RidgeRate

/-! # Contraction for arbitrary estimators satisfying a deleted-design bound
Rosa, arXiv:2512.20503v1, Theorem 1, p. 6. This is the design-loss implication. The
rate conclusion is for every diverging multiplier, including at
the endpoint. The estimator kernel includes the true distribution
of responses conditional on the design.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open EmpiricalGram
open scoped Topology

variable {X F : Type*} [MeasurableSpace X] [MeasurableSpace F]
    {P : Measure X} [IsProbabilityMeasure P] {loss : X → F → ℝ≥0∞}

/-- The functions whose integrated loss under `P` exceeds `t`. -/
def lossTail (P : Measure X) (loss : X → F → ℝ≥0∞) (t : ℝ) :=
  {f | ENNReal.ofReal t < ∫⁻ x, loss x f ∂P}

theorem measurableSet_lossTail (P : Measure X) [IsProbabilityMeasure P]
    (hl : Measurable (Function.uncurry loss)) (t : ℝ) :
    MeasurableSet (lossTail P loss t) :=
  measurableSet_lt measurable_const hl.lintegral_prod_left

/-- The leave-one-out risk of the estimator `Q` satisfies an oracle inequality whose average
error, rank, and tail terms have the polynomial orders set by `p` and `β`. -/
def HasDesignBound (P : Measure X) {n : ℕ} (Q : Kernel (Fin n → X) F)
    (loss : X → F → ℝ≥0∞) (C V B A D p β : ℝ) :=
  ∃ (E U W : X → ℝ) (b j t : ℝ),
    Integrable E P ∧ Integrable U P ∧ Integrable W P ∧ 0 ≤ t ∧
    ((n+1:ℝ)*(∫ z, E z ∂P)+b)+(n+1:ℝ)*(∫ z, W z ∂P) ≤ A*(n+1:ℝ)^(1-β) ∧
    j+(n+1:ℝ)*(∫ z, U z ∂P) ≤ D*(n+1:ℝ)^p ∧
    t ≤ B*(n+1:ℝ)^(1-β-p) ∧
    ∀ᵐ x ∂sample P (n+1),
      (∑ i, testLoss Q loss (split i x)) ≤ ENNReal.ofReal
        (oracle C V t ((∑ i, E (x i))+b) j (∑ i, U (x i)) (∑ i, W (x i))) ∧
      0 ≤ oracle C V t ((∑ i, E (x i))+b) j (∑ i, U (x i)) (∑ i, W (x i))

theorem randomDesign_contraction
    {Q : ∀ n, Kernel (Fin n → X) F} [∀ n, IsMarkovKernel (Q n)]
    (hl : Measurable (Function.uncurry loss))
    {C V B A D p β : ℝ} (hc : 0 ≤ C) (hv : 0 ≤ V) (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hd : 0 ≤ D) (hβ : 0 ≤ β) (hex : β+p ≤ 1)
    (h : ∀ᶠ n in atTop, HasDesignBound P (Q n) loss C V B A D p β)
    {M : ℕ → ℝ} (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => ∫⁻ x,
      Q n x (lossTail P loss ((M n*(n:ℝ)^(-(β/2)))^2)) ∂sample P n) atTop (𝓝 0) := by
  refine tendsto_any_diverging_multiplier hm (L := riskConstant A D C V B) ?_
  filter_upwards [h,hm.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with n h₀ hm' hn
  obtain ⟨E,U,W,b,j,t,hi,hu,hw,ht,h₁,h₂,h₃,h₄⟩ := h₀
  refine le_trans
      (lintegral_sample_le_ofReal_oracle hl (measurableSet_lossTail P hl _) (by positivity)
    (fun _ hf => le_of_lt hf) hi hu hw h₄) (ENNReal.ofReal_le_ofReal ?_)
  exact scaled_budget_le hβ hn hm' (by unfold riskConstant;positivity)
    (oracle_le_riskConstant (by linarith [Nat.cast_nonneg (α := ℝ) n]) hex hc hv ht hb hd h₁ h₂ h₃)

end NonparametricBayes.RidgeRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NetworkCodes

/-! # Joint selection and functional contraction at different rates
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorems 1–2, p. 11. The same evidence event controls both
statements. Covering cost can exceed the selection price.
All assertions hold for every posterior version.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Hellinger RegressionTree
attribute [local instance] isProbabilityMeasure_priced

variable {Θ X J : Type*} [Fintype J] [MeasurableSpace Θ] [MeasurableSpace X]
    {G : Measure X} [IsProbabilityMeasure G] {γ : Measure Θ} [IsProbabilityMeasure γ]
    {n : ℕ} {K : Kernel Θ (Fin n → X × ℝ)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X × ℝ) Θ} [IsMarkovKernel R]
    {e D : Θ → ℝ} {u v r w δ z : ℝ} {W A : Set Θ} {f : X → ℝ}

theorem structured_risk (hR : IsPosterior (priced γ (cost n e D)) K R)
    (hw : MeasurableSet W) (hm : ENNReal.ofReal (exp (-v)) ≤ γ W)
    (hc : ∀ θ ∈ W, v + cost n e D θ ≤ n*u)
    (he : Measurable e) (hd : Measurable D) (hu : 5*u ≤ n)
    (hr : 0 ≤ r) (hv : 5*u ≤ r^2) (hp : 0 < u) (hn : 0 < n)
    (hf : Measurable f) (q : Θ → X → ℝ) (hq : ∀ θ, Measurable (q θ))
    (hk : ∀ θ ∈ W ∪ sieve n e D r, K θ =
      sampleLaw (regressionLaw G (hq θ) (fixedNoiseVariance 1)) n)
    (hM : ∀ θ ∈ W ∪ sieve n e D r, ∀ᵐ x ∂G, |f x-q θ x| ≤ 2)
    (hz : ∀ θ ∈ W, ∀ᵐ x ∂G, |f x-q θ x| ≤ z)
    (hi : populationCost 1 1 2 * z^2 < u)
    (centers : J → X → ℝ) (hj : (Fintype.card J:ℝ) ≤ exp (n*w))
    (hnet : ∀ θ ∈ sieve n e D r, ∃ j, ∀ᵐ x ∂G, |q θ x-centers j x| ≤ δ)
    (hδ : (2*δ)^2 ≤ w) (hwider : u ≤ w)
    (ha : MeasurableSet A) (hA : ∀ θ ∈ A ∩ sieve n e D r, 300*w ≤ designError G f (q θ)) :
    let P := sampleLaw (regressionLaw G hf (fixedNoiseVariance 1)) n
    (∫⁻ y, R y (sieve n e D r)ᶜ ∂P) ≤ quadraticError (n*u) ∧
    (∫⁻ y, R y A ∂P) ≤ quadraticError (n*u) := by
  have hs : (1:ℝ) ∈ Icc 1 1 := ⟨le_rfl,le_rfl⟩
  have hcost : 0 ≤ populationCost 1 1 2 := add_nonneg (scaleCost_nonneg _ _) (by norm_num)
  have ht (θ) (hθ : θ ∈ W) :
      populationCost 1 1 2 * (designError G f (q θ)+(1-1)^2) < u := by
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (designError_le_sq (hz θ hθ)) hcost) hi
  constructor
  · exact selection_le hR hw hm hc he hd hu hr hv hp hn (fun θ hθ =>
      ⟨_,inferInstance,hk θ (.inl hθ),inKLRegion_population_witness hf (hq θ) (hM θ (.inl hθ))
        zero_lt_one hs hs hp (ht θ hθ)⟩)
  obtain ⟨h₁,h₂⟩ := graph_price hw hm hc he hd hu hr hv
  refine wider_risk_le hR hf q hq (fun _ => 1) zero_lt_one hs hp hwider hn hk
    (fun _ _ => hs) hM hw h₁ ht h₂ (hasCells_populationGap centers hj hnet hδ) ha ?_
  intro θ hθ
  linarith [hA θ hθ]

end NonparametricBayes.DeepGaussianProcess

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GraphWitness

/-! # Joint regression bound from a local graph block
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorems 1–2, p. 11. Conditional mass is taken under the
unpenalized graph kernel. Only finite subfamilies of the sieve
require approximation. The local and global scales need not agree.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open RegressionTree Hellinger
attribute [local instance] isProbabilityMeasure_priced

variable {Λ F X : Type*} [MeasurableSpace Λ] [MeasurableSpace F] [MeasurableSpace X]
    {B : Set Λ} {γ : Measure Λ} [IsProbabilityMeasure γ]
    {κ : Kernel Λ F} [IsMarkovKernel κ] {W A : Set (Λ × F)}
    {n : ℕ} {e D : Λ → ℝ} {a b Q L ε C d r w z δ : ℝ}
    {G : Measure X} [IsProbabilityMeasure G] {f : X → ℝ}
    {K : Kernel (Λ × F) (Fin n → X × ℝ)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X × ℝ) (Λ × F)} [IsMarkovKernel R]

/-- The pairs whose structure has resolution at most `r` and complexity at most the sieve bound.
-/
def kept (n : ℕ) (e D : Λ → ℝ) (r : ℝ) : Set (Λ × F) :=
  sieve n (e ∘ Prod.fst) (D ∘ Prod.fst) r

theorem graph_regression_risk_le
    (hR : IsPosterior (priced (γ ⊗ₘ κ) (cost n (e ∘ Prod.fst) (D ∘ Prod.fst))) K R)
    (hw : MeasurableSet W) (hb : MeasurableSet B)
    (hγ : ENNReal.ofReal (exp (-a)) ≤ γ B)
    (hκ : ∀ i ∈ B, ENNReal.ofReal (exp (-(L*(n*ε^2)))) ≤ κ i (Prod.mk i ⁻¹' W))
    (hW : ∀ y ∈ W, y.1 ∈ B)
    (he : ∀ i ∈ B, |e i| ≤ Q*ε) (hd : ∀ i ∈ B, D i ≤ d)
    (ha : a + exp (exp d) ≤ b*(n*ε^2)) (hc : b+L+Q^2 ≤ C)
    (he' : Measurable e) (hd' : Measurable D)
    (hu : 5*(C*ε^2) ≤ n) (hr : 0 ≤ r) (hv : 5*(C*ε^2) ≤ r^2)
    (hp : 0 < C*ε^2) (hn : 0 < n)
    (hf : Measurable f) (q : Λ × F → X → ℝ) (hq : ∀ θ, Measurable (q θ))
    (hk : ∀ θ ∈ W ∪ kept n e D r, K θ =
      sampleLaw (regressionLaw G (hq θ) (fixedNoiseVariance 1)) n)
    (hM : ∀ θ ∈ W ∪ kept n e D r, ∀ᵐ x ∂G, |f x-q θ x| ≤ 2)
    (hz : ∀ θ ∈ W, ∀ᵐ x ∂G, |f x-q θ x| ≤ z)
    (hi : populationCost 1 1 2 * z^2 < C*ε^2)
    (hδ : 0 ≤ δ) (hw' : (4*δ)^2 ≤ w)
    (h : ∀ T : Finset (Λ × F), (T : Set (Λ × F)) ⊆ kept n e D r →
      ∃ U : Finset (X → ℝ), (U.card:ℝ) ≤ exp (n*w) ∧
      ∀ θ ∈ T, ∃ g ∈ U, ∀ x, |q θ x-g x| ≤ δ)
    (hwider : C*ε^2 ≤ w)
    (ha' : MeasurableSet A) (hA : ∀ θ ∈ A ∩ kept n e D r, 300*w ≤ designError G f (q θ)) :
    let P := sampleLaw (regressionLaw G hf (fixedNoiseVariance 1)) n
    (∫⁻ y, R y (kept n e D r)ᶜ ∂P) ≤ quadraticError (n*(C*ε^2)) ∧
    (∫⁻ y, R y A ∂P) ≤ quadraticError (n*(C*ε^2)) := by
  obtain ⟨hm,hc'⟩ := ofReal_le_measure_compProd_and_add_le_sq hw hb hγ hκ hW he hd ha hc
  obtain ⟨N,hN,g,hg,hz'⟩ := exists_expected_cells hδ hw' h
  refine structured_risk hR hw hm hc' (he'.comp measurable_fst) (hd'.comp measurable_fst)
    hu hr hv hp hn hf q hq hk hM hz hi g ?_ ?_ hz' hwider ha' hA
  · simpa using hN
  intro θ hθ
  obtain ⟨j,hj⟩ := hg θ hθ
  exact ⟨j,ae_of_all _ hj⟩

end NonparametricBayes.DeepGaussianProcess

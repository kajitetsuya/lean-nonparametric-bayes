/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GraphPenalty
public import NonparametricBayes.Testing.IIDTests

/-! # Model selection without identifying the true label
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 1, PDF p. 11. A common local price and common
information bounds suffice uniformly over any class of truths.
The loss event is on the joint parameter of the posterior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Hellinger
open scoped Topology
attribute [local instance] isProbabilityMeasure_priced

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {γ : Measure Θ} [IsProbabilityMeasure γ] {P : Measure X} [IsProbabilityMeasure P]
    {n : ℕ} {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R]
    {e D : Θ → ℝ} {u v r : ℝ} {W : Set Θ}

theorem selection_le (hR : IsPosterior (priced γ (cost n e D)) K R)
    (hw : MeasurableSet W) (hm : ENNReal.ofReal (exp (-v)) ≤ γ W)
    (hc : ∀ θ ∈ W, v + cost n e D θ ≤ n*u)
    (he : Measurable e) (hd : Measurable D) (hu : 5*u ≤ n)
    (hr : 0 ≤ r) (hv : 5*u ≤ r^2) (hp : 0 < u) (hn : 0 < n)
    (hi : ∀ θ ∈ W, ∃ Q : Measure X, ∃ _ : IsProbabilityMeasure Q, K θ = sampleLaw Q n ∧
      InKLRegion P Q (ENNReal.ofReal u) (ENNReal.ofReal u)) :
    (∫⁻ y, R y (sieve n e D r)ᶜ ∂sampleLaw P n) ≤ quadraticError (n*u) := by
  obtain ⟨h₁,h₂⟩ := graph_price hw hm hc he hd hu hr hv
  refine hR.individual_quadratic_le (measurableSet_sieve he hd).compl hw (by positivity) h₁
    ?_ h₂ prob_le_one ?_
  · intro θ hθ
    obtain ⟨Q,hQ,hk,hh⟩ := hi θ hθ
    have ht := exists_iid_information hp.le n hh
    unfold centeredLogMoment at ht ⊢
    rwa [hk]
  exact ⟨0,measurable_const,fun _ => bot_le,by simp,fun _ h => (h.1 h.2).elim⟩

theorem tendsto_uniform {ι J : Type*} {l : Filter ι} {I : ι → ℝ}
    {A : ι → Set J} {p : ι → J → ℝ≥0∞}
    (ht : Tendsto I l atTop)
    (hb : ∀ᶠ i in l, ∀ j ∈ A i, p i j ≤ quadraticError (I i)) :
    Tendsto (fun i => ⨆ j ∈ A i, p i j) l (𝓝 0) :=
  tendsto_quadratic ht (hb.mono fun _ h => iSup_le fun j => iSup_le (h j))

end NonparametricBayes.DeepGaussianProcess

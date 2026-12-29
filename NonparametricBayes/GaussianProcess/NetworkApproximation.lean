/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ZeroProcess

/-! # Constructing finite graph covers from propagated errors
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Lemma 17. Allow a different lower smoothness corner for each
finite subset of the sieve. Codes are tuples of neuron indices.
A single code per predictor must work for every input.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

variable {X Θ J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    {C : ∀ j, I j → Type*} [∀ j i, Fintype (C j i)]
    {H L δ : ℝ} {F : Finset Θ} {q : Θ → X → ℝ}

def Approximates (B E δ : ℝ) (z : ℝ) : Prop :=
  ∃ m : ℕ, ∃ d e β : ℕ → ℝ, d m = |z| ∧ d 0 = 0 ∧ (∀ i, 0 ≤ d i) ∧
    (∀ i < m, β i ∈ Ioc (0:ℝ) 1) ∧ (∀ i < m, 0 ≤ e i) ∧
    (∀ i < m, d (i+1) ≤ e i+B*(d i)^(β i)) ∧
    (∀ i < m, (e i)^(downstream β i m) ≤ E) ∧
    m*(max 1 B)^m*E ≤ δ

theorem Approximates.bound_le {B E z : ℝ} (h : Approximates B E δ z) (he : 0 ≤ E) :
    |z| ≤ δ := by
  obtain ⟨m,d,e,β,hz,h₀,hd,hβ,he',hw,hp,hδ⟩ := h
  rw [← hz]
  exact (stack_error_le he hd h₀ m hβ he' hw hp).trans hδ

theorem exists_outputs {b : ∀ j, I j → ℝ} {B E : ℝ}
    (hj : (Fintype.card J:ℝ) ≤ exp H)
    (hi : ∀ j i, (Fintype.card (C j i):ℝ) ≤ exp (b j i))
    (hs : ∀ j, ∑ i, b j i ≤ L) (he : 0 ≤ E)
    (p : (Σ j, (∀ i, C j i)) → X → ℝ)
    (h : ∀ θ ∈ F, ∃ k, ∀ x, Approximates B E δ (q θ x-p k x)) :
    ∃ T : Finset (X → ℝ), (T.card:ℝ) ≤ exp (H+L) ∧
      ∀ θ ∈ F, ∃ f ∈ T, ∀ x, |q θ x-f x| ≤ δ := by
  refine ⟨Finset.univ.image p,?_,?_⟩
  · refine le_trans ?_ (card_sigma_le_exp_add hj hi hs)
    exact_mod_cast (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq Finset.card_univ
  intro θ hθ
  obtain ⟨k,hk⟩ := h θ hθ
  exact ⟨p k,Finset.mem_image_of_mem p (Finset.mem_univ k),fun x => (hk x).bound_le he⟩

theorem exists_usable_cover {S : Set Θ} (hd : 0 ≤ δ)
    (hn : ∀ F : Finset Θ, (F : Set Θ) ⊆ S →
      ∃ T : Finset (X → ℝ), (T.card:ℝ) ≤ exp H ∧
      ∀ θ ∈ F, ∃ f ∈ T, ∀ x, |q θ x-f x| ≤ δ) :
    ∃ N : ℕ, (N:ℝ) ≤ exp H ∧ ∃ centers : Fin N → X → ℝ,
      ∀ θ ∈ S, ∃ j, ∀ x, |q θ x-centers j x| ≤ 2*δ := by
  obtain ⟨T,_,hc,hT⟩ := exists_internal_cover hd hn
  let e := Fintype.equivFin (↥T)
  refine ⟨_,by simpa using hc,fun i => q (e.symm i).val,?_⟩
  intro θ hθ
  obtain ⟨η,hη,he⟩ := hT θ hθ
  exact ⟨e ⟨η,hη⟩,by simpa using he⟩

end NonparametricBayes.DeepGaussianProcess

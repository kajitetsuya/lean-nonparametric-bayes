/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RidgeDesign

/-! # Integrating the leave-one-out bound and controlling posterior tails
Rosa, arXiv:2512.20503v1, Theorem 1. Affordability needs three integrable functions of
a single point. No measurability assumption on choices used to
prove the deterministic inequality is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open EmpiricalGram
attribute [local instance] isProbabilityMeasure_sample

variable {X F : Type*} [MeasurableSpace X] [MeasurableSpace F]
    {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}

theorem integrable_sum_and_integral_sample_eq_integral {f : X → ℝ} (hf : Integrable f P) (n : ℕ) :
    Integrable (fun x : Fin n → X => ∑ i, f (x i)) (sample P n) ∧
    (∫ x, ∑ i, f (x i) ∂sample P n) = n*(∫ y, f y ∂P) := by
  have he (i : Fin n) : MeasurePreserving (fun x => x i) (sample P n) P :=
    measurePreserving_eval _ i
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun x => f (x i)) (sample P n) :=
    (he i).integrable_comp_of_integrable hf
  have h (i : Fin n) : (∫ x, f (x i) ∂sample P n) = ∫ y, f y ∂P := by
    have ha' : AEStronglyMeasurable f ((sample P n).map (fun x => x i)) := by
      rw [(he i).map_eq];exact hf.aestronglyMeasurable
    rw [← integral_map (he i).measurable.aemeasurable ha',(he i).map_eq]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem integrable_oracle_and_integral_sample_eq_oracle {E U D : X → ℝ} (he : Integrable E P)
    (hu : Integrable U P)
    (hd : Integrable D P) (C V B b j : ℝ) (n : ℕ) :
    let cost := fun x : Fin n → X =>
      oracle C V B ((∑ i, E (x i))+b) j (∑ i, U (x i)) (∑ i, D (x i))
    Integrable cost (sample P n) ∧ (∫ x, cost x ∂sample P n) =
      oracle C V B (n*(∫ z, E z ∂P)+b) j (n*∫ z, U z ∂P) (n*∫ z, D z ∂P) := by
  obtain ⟨iE,hE⟩ := integrable_sum_and_integral_sample_eq_integral he n
  obtain ⟨iU,hU⟩ := integrable_sum_and_integral_sample_eq_integral hu n
  obtain ⟨iD,hD⟩ := integrable_sum_and_integral_sample_eq_integral hd n
  have hi : Integrable (fun x => (∑ i, E (x i))+b) (sample P n) :=
    iE.add (integrable_const b)
  have h₁ : Integrable (fun x => (∑ i, E (x i))+b+(∑ i, D (x i))) (sample P n) :=
    hi.add iD
  have h₂ : Integrable (fun x => j+(∑ i, U (x i))) (sample P n) := (integrable_const j).add iU
  refine ⟨(h₁.const_mul _).add (h₂.const_mul _),?_⟩
  unfold oracle
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hi iD,integral_add iE (integrable_const b),
    integral_add (integrable_const j) iU,hE,hU,hD,integral_const,integral_const,
    probReal_univ,one_smul,one_smul]

theorem lintegral_sample_le_ofReal_oracle {Q : Kernel (Fin n → X) F} [IsMarkovKernel Q]
    {loss : X → F → ℝ≥0∞} (hl : Measurable (Function.uncurry loss))
    {A : Set F} (ha : MeasurableSet A)
    {t C V B b j : ℝ} (ht : 0 < t)
    (hA : ∀ f ∈ A, ENNReal.ofReal t ≤ ∫⁻ z, loss z f ∂P)
    {E U D : X → ℝ} (he : Integrable E P) (hu : Integrable U P) (hd : Integrable D P)
    (h : ∀ᵐ x ∂sample P (n+1),
      (∑ i, testLoss Q loss (split i x)) ≤ ENNReal.ofReal
        (oracle C V B ((∑ i, E (x i))+b) j (∑ i, U (x i)) (∑ i, D (x i))) ∧
      0 ≤ oracle C V B ((∑ i, E (x i))+b) j (∑ i, U (x i)) (∑ i, D (x i))) :
    (∫⁻ x, Q x A ∂sample P n) ≤ ENNReal.ofReal
      (oracle C V B (((n:ℝ)+1)*(∫ z, E z ∂P)+b) j ((n+1:ℝ)*∫ z, U z ∂P)
        ((n+1:ℝ)*∫ z, D z ∂P) / ((n+1:ℝ)*t)) := by
  obtain ⟨hi,hi'⟩ := integrable_oracle_and_integral_sample_eq_oracle he hu hd C V B b j (n+1)
  rw [Nat.cast_add_one] at hi'
  rw [ENNReal.ofReal_div_of_pos (by positivity),← hi',
    ofReal_integral_eq_lintegral_ofReal hi (h.mono fun _ hx => hx.2)]
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm,ENNReal.ofReal_mul (by positivity),mul_assoc,
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  exact (add_le_lintegral_sample hl ha hA).trans (lintegral_mono_ae (h.mono fun _ hx => hx.1))

end NonparametricBayes.RidgeRegression

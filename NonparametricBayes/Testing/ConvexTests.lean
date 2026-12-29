/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ConvexLaws
public import NonparametricBayes.Testing.LocalizeHull
public import NonparametricBayes.Testing.ProductMinimax
public import NonparametricBayes.Testing.WeightedTest

/-! # Exponential tests over products of convex alternatives
GV (2017), Corollary D.7 and Proposition D.8, pp. 539–540.
Each component may have its own separation and reference.
-/
@[expose] public section
open MeasureTheory Filter Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

theorem testable_convex_product_test {ι Θ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ P : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, IsProbabilityMeasure (P i)]
    (hp : ∀ i, P i ≪ μ i) {S : ∀ i, Set (Measure (X i))}
    (hs : ∀ i, Convex ℝ≥0 (S i)) (hf : ∀ i, ∀ Q ∈ S i, IsProbabilityMeasure Q)
    (hq : ∀ i, ∀ Q ∈ S i, Q ≪ μ i)
    {d : ι → ℝ} (hd : ∀ i, ∀ Q ∈ S i, d i ≤ (hellingerSq (P i) Q).toReal)
    {K : Θ → Measure (∀ i, X i)} {A : Set Θ} (hk : ∀ θ ∈ A, K θ ∈ tensorLaws S)
    {c : ℝ} (hc : 0 < c) :
    Testable (Measure.pi P) K A
      (ENNReal.ofReal (c * exp (-(∑ i, d i)/2)))
      (ENNReal.ofReal (c⁻¹ * exp (-(∑ i, d i)/2))) := by
  have hi : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q := by
    intro i Q hQ
    have := hf i Q hQ
    infer_instance
  have h := rpow_mul_rpow_mem_attainableRisks μ P hp hi hq zero_le_one (sq_nonneg c)
    (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (U := fun i => exp (-(d i/2))) (fun i => (exp_pos _).le)
    (fun i g hg => by
      rw [show (1:ℝ)-1/2=1/2 by norm_num]
      exact convex_half_power_le (hp i) (hs i) (hf i) (hq i) (hd i) hg)
  rw [Real.one_rpow,one_mul,show (1:ℝ)-1/2=1/2 by norm_num,
    ← Real.sqrt_eq_rpow,Real.sqrt_sq hc.le,← Real.exp_sum,Finset.sum_neg_distrib,
    ← Finset.sum_div,← neg_div] at h
  exact testable_of_weighted (fun θ hθ => isFiniteMeasure_tensorLaws hi _ (hk θ hθ)) hk hc h

variable {X Θ : Type*} [MeasurableSpace X] {μ P : Measure X}
    [SigmaFinite μ] [IsProbabilityMeasure P]

/-- Equal-factor specialization. Alternatives may vary across coordinates. -/
theorem testable_convex_repeated_test (n : ℕ) (hp : P ≪ μ)
    {S : Set (Measure X)} (hs : Convex ℝ≥0 S)
    (hf : ∀ Q ∈ S, IsProbabilityMeasure Q) (hq : ∀ Q ∈ S, Q ≪ μ)
    {d : ℝ} (hd : ∀ Q ∈ S, d ≤ (hellingerSq P Q).toReal)
    {K : Θ → Measure (Fin n → X)} {A : Set Θ}
    (hk : ∀ θ ∈ A, ∃ q : Fin n → Measure X, (∀ i, q i ∈ S) ∧ K θ = Measure.pi q)
    {c : ℝ} (hc : 0 < c) :
    Testable (Measure.pi fun _ : Fin n => P) K A
      (ENNReal.ofReal (c * exp (-(n*d)/2))) (ENNReal.ofReal (c⁻¹ * exp (-(n*d)/2))) := by
  have hl : ∀ θ ∈ A, K θ ∈ tensorLaws (fun _ : Fin n => S) := by
    intro θ hθ
    obtain ⟨q,hq',he⟩ := hk θ hθ
    exact ⟨q,fun i _ => hq' i,he.symm⟩
  simpa using testable_convex_product_test (fun _ : Fin n => μ) (fun _ => P) (fun _ => hp)
    (S := fun _ => S) (fun _ => hs) (fun _ => hf) (fun _ => hq)
    (d := fun _ => d) (fun _ => hd) hl hc

end NonparametricBayes

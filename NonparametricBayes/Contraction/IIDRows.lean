/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.IIDContraction

/-! # Contraction for rows of independent observations
The truth, the model, the prior, and the number of observations may change along any filter. With truths chosen along the
filter this gives contraction uniformly over a class of truths. A generalization of `contracts_iid`, after
GV (2017), Theorem 8.9, p. 197, whose hypotheses are stated for each index. It implies `contracts_iid_of_geometry`.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

open Hellinger

theorem contracts_iid_rows {ι : Type*} {l : Filter ι} {m : ι → ℕ} {Θ X : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (Fin (m i) → X i)]
    {P M : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, SigmaFinite (M i)]
    {π : ∀ i, Measure (Θ i)} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ i, Kernel (Θ i) (Fin (m i) → X i)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ i, Kernel (Fin (m i) → X i) (Θ i)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : ∀ i, Θ i → Measure (X i)) [∀ i θ, IsProbabilityMeasure (q i θ)]
    (hK : ∀ n θ, K n θ = sampleLaw (q n θ) (m n))
    (hp : ∀ i, P i ≪ M i) (hq : ∀ i θ, q i θ ≪ M i)
    (loss : ∀ i, Θ i → ℝ≥0∞) (A S W : ∀ i, Set (Θ i)) (ha : ∀ n, MeasurableSet (A n))
    {ε w : ι → ℝ} {C D : ℝ} (hc : 0 ≤ C)
    (hr : ∀ᶠ n in l, 0 < ε n ∧ 0 ≤ w n ∧ w n ≤ ε n ^ 2)
    (ht : Tendsto (fun n => (m n:ℝ) * w n) l atTop)
    (hA : ∀ᶠ n in l, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss n θ} ⊆ A n)
    (hm : ∀ᶠ n in l, MeasurableSet (W n) ∧
      ENNReal.ofReal (Real.exp (-(C*(m n*w n)))) ≤ π n (W n))
    (hkl : ∀ᶠ n in l, ∀ θ ∈ W n,
      InKLRegion (P n) (q n θ) (ENNReal.ofReal (w n)) (ENNReal.ofReal (w n)))
    (hs : ∀ᶠ n in l, π n ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-((C+3)*(m n*w n)))))
    (hcov : ∀ᶠ n in l, HasCells (S n)
      (fun θ η => (hellingerSq (q n θ) (q n η)).toReal) (ε n ^ 2) (m n * ε n ^ 2))
    (hd : ∀ᶠ n in l, ∀ θ ∈ A n ∩ S n,
      6 * (C+3+1) * ε n ^ 2 ≤ (hellingerSq (P n) (q n θ)).toReal) :
    Contracts l (fun n => sampleLaw (P n) (m n)) R loss
      (fun n => ENNReal.ofReal (ε n)) := by
  have hα : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(m n*w n)))) l (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  apply contracts_of_budget_bound (C := D) _ A ha hA hα ht ht
  · filter_upwards [hr, ht.eventually (eventually_gt_atTop 0), hm, hkl, hs, hcov, hd]
      with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact (hR n).risk_iid_le (q n) (ha n) h₃.1 (fun θ _ => hK n θ)
      h₁.2.1 h₂ h₁.2.2 hc h₃.2 h₄ h₅ le_rfl
      (hasTestCover_iid (q n) (fun θ _ => hK n θ) (hp n) (fun θ _ => hq n θ) (sq_nonneg _) h₆ h₇)
  · filter_upwards [hr] with n hn
    exact ⟨ENNReal.ofReal_pos.mpr hn.1, ENNReal.ofReal_lt_top⟩

end NonparametricBayes

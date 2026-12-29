/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.IID

/-! # Two-radius contraction for i.i.d. experiments

GV (2017), Theorem 8.9, pp. 197–198. The cover is given on the whole sieve.
We select a test center within each occupied piece of the bad set. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace X]

/-- A global cell cover gives a testing cover. In squared units, within-cell
Hellinger diameter s and separation 6(B+1)s suffice for test exponent B n s.
The reference is fixed before selecting centers, as in GV D.9, p. 540. -/
theorem hasTestCover_iid {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {n : ℕ} {A S : Set Θ} (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {K : Θ → Measure (Fin n → X)} (hK : ∀ θ ∈ A ∩ S, K θ = sampleLaw (q θ) n)
    (hp : P ≪ M) (hq : ∀ θ ∈ A ∩ S, q θ ≪ M)
    {s B : ℝ} (hs : 0 ≤ s)
    (hc : HasCells S (fun θ η => (hellingerSq (q θ) (q η)).toReal) s (n*s))
    (hd : ∀ θ ∈ A ∩ S, 6 * (B+1) * s ≤ (hellingerSq P (q θ)).toReal) :
    HasTestCover (sampleLaw P n) K (A ∩ S) (n*s) (B*(n*s)) := by
  apply hc.hasTestCover_min
  intro θ hθ
  have hsep := mul_le_mul_of_nonneg_left (hd θ hθ) (Nat.cast_nonneg n)
  have hn := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hs
  let U := {η | η ∈ A ∩ S ∧ (hellingerSq (q θ) (q η)).toReal ≤ s}
  have hu : B*(n*s) ≤ (∑ _i : Fin n, (hellingerSq P (q θ)).toReal) / 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hv (η) (hη : η ∈ U) :
      B*(n*s) + ∑ _i : Fin n, (hellingerSq (q θ) (q η)).toReal ≤
      (∑ _i : Fin n, (hellingerSq (q θ) P).toReal) / 6 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hellingerSq_swap_of_ac (hq θ hθ) hp]
    linarith [mul_le_mul_of_nonneg_left hη.2 (Nat.cast_nonneg n)]
  have ht := testable_product_ball (P := fun _ : Fin n => P) (Q := fun _ => q θ)
    (M := fun _ => M) (A := U) (K := K) (fun _ => hp) (fun _ => hq θ hθ)
    (fun η _ => q η) (fun η hη => hK η hη.1) (fun η hη _ => hq η hη.1)
    hu hv (c := 1) one_ne_zero ENNReal.one_ne_top
  simpa only [inv_one, one_mul] using ht

variable [MeasurableSpace Θ]

/-- I.i.d. contraction for a loss controlled by Hellinger separation on the sieve.
w is the **squared** prior radius. The testing radius ε may be larger. Priors,
sieves, and witnesses may all vary with n. The loss may have a measurable envelope
for its bad set. Compare GV (8.2)–(8.7), pp. 196–198. -/
theorem contracts_iid [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {π : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hK : ∀ n θ, K n θ = sampleLaw (q θ) n)
    (hp : P ≪ M) (hq : ∀ θ, q θ ≪ M)
    (loss : Θ → ℝ≥0∞) (A S W : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {ε w : ℕ → ℝ} {C D : ℝ} (hc : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < ε n ∧ 0 ≤ w n ∧ w n ≤ ε n ^ 2)
    (ht : Tendsto (fun n : ℕ => (n:ℝ) * w n) atTop atTop)
    (hA : ∀ᶠ n in atTop, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss θ} ⊆ A n)
    (hm : ∀ᶠ n in atTop, MeasurableSet (W n) ∧
      ENNReal.ofReal (Real.exp (-(C*(n*w n)))) ≤ π n (W n))
    (hkl : ∀ᶠ n in atTop, ∀ θ ∈ W n,
      InKLRegion P (q θ) (ENNReal.ofReal (w n)) (ENNReal.ofReal (w n)))
    (hs : ∀ᶠ n in atTop, π n ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-((C+3)*(n*w n)))))
    (hcov : ∀ᶠ n in atTop, HasCells (S n)
      (fun θ η => (hellingerSq (q θ) (q η)).toReal) (ε n ^ 2) (n * ε n ^ 2))
    (hd : ∀ᶠ n in atTop, ∀ θ ∈ A n ∩ S n,
      6 * (C+3+1) * ε n ^ 2 ≤ (hellingerSq P (q θ)).toReal) :
    Contracts atTop (fun n => sampleLaw P n) R (fun _ => loss)
      (fun n => ENNReal.ofReal (ε n)) := by
  have hα : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n*w n)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  apply contracts_of_budget_bound (C := D) _ A ha hA hα ht ht
  · filter_upwards [hr, ht.eventually (eventually_gt_atTop 0), hm, hkl, hs, hcov, hd]
      with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact (hR n).risk_iid_le q (ha n) h₃.1 (fun θ _ => hK n θ)
      h₁.2.1 h₂ h₁.2.2 hc h₃.2 h₄ h₅ le_rfl
      (hasTestCover_iid q (fun θ _ => hK n θ) hp (fun θ _ => hq θ) (sq_nonneg _) h₆ h₇)
  · filter_upwards [hr] with n hn
    exact ⟨ENNReal.ofReal_pos.mpr hn.1, ENNReal.ofReal_lt_top⟩

end NonparametricBayes

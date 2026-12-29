/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.Consistency

/-!
# Sieve consistency with fixed prior and inner KL support

GV (2017), Theorems 6.17 and 6.23, pp. 139–142. Sieve complement and
test errors can have unrelated positive exponents.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P M : Measure X} [IsProbabilityMeasure P]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]

/-- The sieve consequence of GV 6.17. Only eventual bounds on a measurable
sieve are needed. The bad sets need not be fixed in advance across n. -/
theorem ae_tendsto_rejects_sieve (hR : ∀ n, IsPosterior π (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hs : HasKLSupport P q π)
    (A S : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n)) (hS : ∀ n, MeasurableSet (S n))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ht : ∀ᶠ n in atTop, Testable (sampleLaw P n) (K n) (A n ∩ S n)
      (ENNReal.ofReal (Real.exp (-(n*c)))) (ENNReal.ofReal (Real.exp (-(n*c)))))
    (hoff : ∀ᶠ n in atTop, π ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(n*C)))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => R n (prefixSample n ω) (A n)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hoff
  let B := fun n => if N ≤ n then (S n)ᶜ else ∅
  have hb (n) : MeasurableSet (B n) := by unfold B; split; exact (hS n).compl; exact .empty
  have ho (n) : π (B n) ≤ ENNReal.ofReal (Real.exp (-(n*C))) := by
    by_cases hn : N ≤ n
    · simpa only [B, ite_eq_left hn] using hN n hn
    simp [B,hn]
  have h₁ := ae_tendsto_rejects_of_tests hR q hk hs (fun n => A n ∩ S n)
    (fun n => (ha n).inter (hS n)) hc ht
  have h₂ := ae_tendsto_rejects_prior hR q hk hs B hb hC ho
  filter_upwards [h₁,h₂] with ω h₁' h₂'
  have h := h₁'.add h₂'
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  apply le_trans _ (measure_union_le (A n ∩ S n) (B n))
  apply measure_mono
  intro θ hθ
  by_cases hx : θ ∈ S n
  · exact Or.inl ⟨hθ,hx⟩
  exact Or.inr (by simpa only [B, ite_eq_left hn, mem_compl_iff] using hx)

/-- Hellinger entropy consistency for alternatives separated in a possibly
different loss. Only the within-cell Hellinger diameter and the distance to
the truth are used. Compare GV Theorem 6.23, p. 142. -/
theorem ae_tendsto_rejects_entropy [SigmaFinite M]
    (hR : ∀ n, IsPosterior π (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hs : HasKLSupport P q π)
    (hp : P ≪ M) (hq : ∀ θ, q θ ≪ M)
    (A S : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n)) (hS : ∀ n, MeasurableSet (S n))
    {s C : ℝ} (hs₀ : 0 < s) (hC : 0 < C)
    (hcover : ∀ᶠ n in atTop, HasCells (S n)
      (fun θ η => (Hellinger.hellingerSq (q θ) (q η)).toReal) s (n*s))
    (hsep : ∀ᶠ n in atTop, ∀ θ ∈ A n ∩ S n, 18*s ≤ (Hellinger.hellingerSq P (q θ)).toReal)
    (hoff : ∀ᶠ n in atTop, π ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(n*C)))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => R n (prefixSample n ω) (A n)) atTop (𝓝 0) := by
  apply ae_tendsto_rejects_sieve hR q hk hs A S ha hS hs₀ hC _ hoff
  filter_upwards [hcover,hsep] with n hn he
  have h := hasTestCover_iid (K := K n) (A := A n) q (fun θ _ => hk n θ)
    hp (fun θ _ => hq θ) hs₀.le hn (B := 2) (fun θ hθ => by norm_num; exact he θ hθ)
  exact h.testable (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg n) hs₀.le])

end NonparametricBayes

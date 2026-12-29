/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Amplification
public import NonparametricBayes.Consistency.Consistency

/-! # Consistency via one fixed weak test per neighborhood
GV (2017), Theorem 6.16, p. 138. We extract no convergence rates for
the original sequence of weak tests. One block suffices.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

private theorem block_exponent {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    ENNReal.ofReal (3/4) ^ (n/m) ≤
      ENNReal.ofReal (Real.exp (-(n * (-Real.log (3/4) / (2*m))))) := by
  have hn' : n ≤ 2 * m * (n/m) := by
    have h₁ := Nat.mod_lt n hm
    have h₂ := Nat.mod_add_div n m
    have h₃ : m ≤ m * (n/m) := by
      exact Nat.le_mul_of_pos_right m (Nat.div_pos hn hm)
    rw [mul_assoc]
    omega
  have hv : (n:ℝ) ≤ 2 * (m:ℝ) * ((n/m:ℕ):ℝ) := by exact_mod_cast hn'
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl : Real.log (3/4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3/4)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = Real.exp (((n/m:ℕ):ℝ) * Real.log (3/4)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 3/4)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, ← neg_div, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonpos_right hv hl.le]

/-- The premise is weaker than requiring uniform consistency of a full test sequence.
The resulting tests are valid for every sufficiently large sample size, including
sizes not divisible by the chosen block size. -/
theorem exists_eventually_testable_sampleLaw {Θ X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] (q : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (q θ)] {A : Set Θ} {m : ℕ} (hm : 0 < m)
    (ht : Testable (sampleLaw P m) (fun θ => sampleLaw (q θ) m) A
      (ENNReal.ofReal (1/8)) (ENNReal.ofReal (1/8))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      Testable (sampleLaw P n) (fun θ => sampleLaw (q θ) n) A
        (ENNReal.ofReal (Real.exp (-(n*c)))) (ENNReal.ofReal (Real.exp (-(n*c)))) := by
  have hl : Real.log (3/4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine ⟨-Real.log (3/4) / (2*m), div_pos (neg_pos.mpr hl) (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨φ, hx, hy, hs, he⟩ := testable_amplify_test q (Nat.div_mul_le_self n m) ht
  exact ⟨φ, hx, hy, hs.trans (block_exponent hm hn),
    fun θ hθ => (he θ hθ).trans (block_exponent hm hn)⟩

/-- Schwartz consistency on a countable local base (GV 6.16, p. 138).
Tests are required only at one positive block length per base member.
No countability or uniformity over truths is asserted. -/
theorem schwartz_consistency {Θ X I : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [Countable I]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hs : HasKLSupport P q π)
    (U : I → Set Θ) (hu : ∀ i, MeasurableSet (U i))
    (ht : ∀ i, ∃ m : ℕ, 0 < m ∧ Testable (sampleLaw P m) (K m) (U i)ᶜ
      (ENNReal.ofReal (1/8)) (ENNReal.ofReal (1/8))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ V : Set Θ, (∃ i, U i ⊆ V) →
      Tendsto (fun n => R n (prefixSample n ω) Vᶜ) atTop (𝓝 0) := by
  apply consistent_of_tests hR q hk hs U hu
  intro i
  obtain ⟨m, hm, h⟩ := ht i
  have he (n) : (⇑(K n)) = fun θ => sampleLaw (q θ) n := funext (hk n)
  rw [he] at h
  simpa only [he] using exists_eventually_testable_sampleLaw q hm h

end NonparametricBayes

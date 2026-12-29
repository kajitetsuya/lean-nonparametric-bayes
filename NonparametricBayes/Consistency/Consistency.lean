/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.Schwartz
public import NonparametricBayes.Testing.IIDTests

/-!
# Pointwise posterior consistency

GV (2017), pp. 123–126 and 138–142. A fixed prior suffices. The prior
witness is allowed to depend on the neighborhood. The proof requires no
uniform lower bound on its mass across neighborhoods.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]

/-- Exponential-test form of Schwartz consistency, GV (2017), pp. 138–140.
A test need only be supplied eventually and the alternative may change with n. -/
theorem ae_tendsto_rejects_of_tests (hR : ∀ n, IsPosterior π (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hs : HasKLSupport P q π)
    (A : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {c : ℝ} (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Testable (sampleLaw P n) (K n) (A n)
      (ENNReal.ofReal (Real.exp (-(n*c)))) (ENNReal.ofReal (Real.exp (-(n*c))))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => R n (prefixSample n ω) (A n)) atTop (𝓝 0) := by
  classical
  obtain ⟨W, hW, hw, hkl⟩ := hs (c/2) (half_pos hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  let u := fun n : ℕ => if N ≤ n then ENNReal.ofReal (Real.exp (-(n*c))) else 1
  have hall (n : ℕ) : Testable (sampleLaw P n) (K n) (A n) (u n)
      (ENNReal.ofReal (Real.exp (-(n*c)))) := by
    by_cases hn : N ≤ n
    · simpa only [u, ite_eq_left hn] using hN n hn
    · exact ⟨fun _ => 1, measurable_const, fun _ => le_rfl, by simp [u, hn], fun _ _ => by simp⟩
  unfold Testable at hall
  choose a hmeas hle hsize hmiss using hall
  let b := fun n x => 1 - a n x
  have hb (n) : Measurable (b n) := measurable_const.sub (hmeas n)
  have hsum : (∑' n, u n) ≠ ∞ := by
    have hf (n) : u n ≠ ∞ := by unfold u; split <;> simp
    have hu : Summable (fun n => (u n).toReal) := by
      apply (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).of_norm_bounded_eventually_nat
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [u, ite_eq_left hn, Real.norm_of_nonneg (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_neg, le_refl]
    have hh := hu.tsum_ofReal_lt_top.ne
    simpa only [ENNReal.ofReal_toReal (hf _)] using hh
  refine extended_schwartz hR q hW hw (fun n θ _ => hk n θ) (half_lt_self hc) hkl A ha
    a b hb (fun n x => (add_tsub_cancel_of_le (hle n x)).ge) ?_ ?_
  · refine ae_tendsto_rejects_of_summable (f := fun n ω => a n (prefixSample n ω))
      (fun n => ((hmeas n).comp (measurePreserving_prefix P n).measurable).aemeasurable) ?_
    refine ne_top_of_le_ne_top hsum (tsum_le_tsum fun n => ?_)
    exact ((measurePreserving_prefix P n).lintegral_comp (hmeas n)).le.trans (hsize n)
  · intro n
    calc
      _ ≤ ∫⁻ _θ in A n, ENNReal.ofReal (Real.exp (-(n*c))) ∂π := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (ha n)] with θ hθ using hmiss n θ hθ
      _ ≤ _ := by
        rw [setLIntegral_const]
        exact (mul_le_mul' le_rfl prob_le_one).trans (mul_one _).le

/-- Consistency on a countable family of neighborhoods. The same sample event
works for every set containing any member of the family, with no measurability
assumption on the enlarged set. GV §6.1 and Theorem 6.16, p. 138. -/
theorem consistent_of_tests {I : Type*} [Countable I]
    (hR : ∀ n, IsPosterior π (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hk : ∀ n θ, K n θ = sampleLaw (q θ) n) (hs : HasKLSupport P q π)
    (U : I → Set Θ) (hu : ∀ i, MeasurableSet (U i))
    (ht : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      Testable (sampleLaw P n) (K n) (U i)ᶜ (ENNReal.ofReal (Real.exp (-(n*c))))
        (ENNReal.ofReal (Real.exp (-(n*c))))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ V : Set Θ, (∃ i, U i ⊆ V) →
      Tendsto (fun n => R n (prefixSample n ω) Vᶜ) atTop (𝓝 0) := by
  have hu' : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ i,
      Tendsto (fun n => R n (prefixSample n ω) (U i)ᶜ) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun i => ?_
    obtain ⟨c,hc,h⟩ := ht i
    exact ae_tendsto_rejects_of_tests hR q hk hs (fun _ => (U i)ᶜ) (fun _ => (hu i).compl) hc h
  filter_upwards [hu'] with ω hω
  rintro V ⟨i,hi⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω i)
    (.of_forall fun _ => bot_le) (.of_forall fun _ => measure_mono (compl_subset_compl.mpr hi))

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ResidualExponent
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Almost sure and exponential control of residual posterior mass
GV (2017), Theorem 8.20, p. 207. Every fixed exponent below one
is available. The endpoint is addressed separately by the finite example.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem scaled_exp_summable {t : ℕ → ℝ} {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hs : Summable (fun n => (Real.sqrt (t n))^(-k))) :
    Summable (fun n => Real.exp (-(a*t n))) := by
  have hu := (hs.mul_left ((Real.sqrt a)^(-k))).mul_left (Real.exp (k^2))
  apply hu.of_norm_bounded_eventually_nat
  filter_upwards [ht] with n hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.mul_rpow (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _),← Real.sqrt_mul ha.le]
  have h := exponential_le_power (Real.sqrt_pos.mpr (mul_pos ha hn)) hk
  rwa [Real.sq_sqrt (mul_pos ha hn).le] at h

/-- Transfer any eventual summable bound on outer probabilities through
measure-preserving observation maps. -/
theorem ae_eventually_notMem_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)] {Y : ∀ n, Ω → X n}
    (hy : ∀ n, MeasurePreserving (Y n) μ (P n))
    (E : ∀ n, Set (X n)) {u : ℕ → ℝ} (hu : Summable u)
    (h : ∀ᶠ n in atTop, P n (E n) ≤ ENNReal.ofReal (u n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Y n ω ∉ E n := by
  let v := fun n => P n (E n)
  have hs : Summable (fun n => (v n).toReal) := by
    refine hu.abs.of_norm_bounded_eventually_nat ?_
    filter_upwards [h] with n hn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans ?_
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  have ht : (∑' n, v n) ≠ ∞ := by
    simpa [v,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hs.tsum_ofReal_lt_top.ne
  exact ae_eventually_notMem (s := fun n => Y n ⁻¹' E n)
    (ne_top_of_le_ne_top ht (tsum_le_tsum fun n => (hy n).measure_preimage_le _))

variable {I : Type*} {L : Filter I} {Θ X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {A W : ∀ i, Set (Θ i)} {t : I → ℝ} {k γ : ℝ}

theorem tendsto_residual_exponential (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (ht : Tendsto t L atTop) (hk : 1 ≤ k) (hγ : γ < 1)
    (h : ∀ᶠ i in L, MeasurableSet (W i) ∧ π i (W i) ≠ 0 ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) k hf ≤ ENNReal.ofReal ((Real.sqrt (t i)) ^ k)) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i)) :
    Tendsto (fun i => P i {x | ENNReal.ofReal (Real.exp (-(γ*t i))) ≤ R i x (A i)})
      L (𝓝 0) := by
  have ha : 0 < (1-γ)/2 := by linarith
  have h1 := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (by linarith : 0 < k)).comp
    ((Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop ha))
  have h2 := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop ha))
  have hh := h1.add h2
  simp only [ENNReal.ofReal_zero,zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h,ht.eventually (eventually_gt_atTop 0)] with i hi hn
  exact residual_two_le (hR i) hi.1 hi.2.1 hn hk hγ hi.2.2.1 hi.2.2.2

end NonparametricBayes

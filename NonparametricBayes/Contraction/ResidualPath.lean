/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ResidualStrong

/-! # Exponential eventual upper bounds on coupled observations
GV (2017), Theorem 8.20, p. 207. The summability hypothesis holds
under the polynomial information condition of 8.19(a). No independence
across rows is needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem ae_eventually_residual_exponential_path_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Θ X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {A W : ∀ i, Set (Θ i)} {t : ℕ → ℝ} {k γ : ℝ} {Y : ∀ i, Ω → X i}
    (hy : ∀ i, MeasurePreserving (Y i) μ (P i))
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (ht : ∀ᶠ i in atTop, 0 < t i) (hk : 1 ≤ k) (hγ : γ < 1)
    (hs : Summable (fun i => (Real.sqrt (t i))^(-k)))
    (h : ∀ᶠ i in atTop, MeasurableSet (W i) ∧ π i (W i) ≠ 0 ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) k hf ≤ ENNReal.ofReal ((Real.sqrt (t i)) ^ k)) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i)) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, R i (Y i ω) (A i) < ENNReal.ofReal (Real.exp (-(γ*t i))) := by
  let a := (1-γ)/2
  have ha : 0 < a := by unfold a; linarith
  have hu := (hs.mul_left (a^(-k))).add
    (scaled_exp_summable ha (by linarith : 0 ≤ k) ht hs)
  let E := fun i => {x | ENNReal.ofReal (Real.exp (-(γ*t i))) ≤ R i x (A i)}
  have he : ∀ᶠ i in atTop, P i (E i) ≤ ENNReal.ofReal
      (a^(-k) * (Real.sqrt (t i))^(-k) + Real.exp (-(a*t i))) := by
    filter_upwards [ht,h] with i hi hw
    rw [ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,
      ← Real.mul_rpow ha.le (Real.sqrt_nonneg _)]
    exact residual_two_le (hR i) hw.1 hw.2.1 hi hk hγ hw.2.2.1 hw.2.2.2
  filter_upwards [ae_eventually_notMem_of_measurePreserving hy E hu he] with ω hw
  exact hw.mono fun _ hn => lt_of_not_ge hn

end NonparametricBayes

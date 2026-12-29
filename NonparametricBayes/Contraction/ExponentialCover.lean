/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ExponentialRisk
public import NonparametricBayes.Testing.IIDTests

/-! # From a power-tail witness to exponential i.i.d. risk
Kaji (2026), Theorem 1, and GV (2017), Problems 8.6–8.8, p. 230.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- Explicit exponent given by the two upper bounds in Kaji Theorem 1. -/
noncomputable def logMGFBudget (c δ r a : ℝ) : ℝ :=
  δ * (klUpperCoeff c * r + δ⁻¹ * a) + (bernsteinUpperCoeff c δ * r + 2*a)/2

private theorem offSieve_exp {m L E b t : ℝ} (hm : Real.exp (-L) ≤ m)
    (he : L + t + b + Real.log 4 ≤ E) :
    ENNReal.ofReal (Real.exp (-E)) + ENNReal.ofReal (Real.exp (-E)) ≤
      ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (m/2) * ENNReal.ofReal (Real.exp (-b)) := by
  have hpos := (Real.exp_pos _).trans_le hm
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  have hh : Real.exp (-E) ≤ Real.exp (-t) * Real.exp (-L) * Real.exp (-b) / 4 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_log (by norm_num : (0:ℝ) < 4),
      ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ Real.exp (-t) * Real.exp (-b) by positivity)]

/-- The witness and sieve are independent choices. E pays for entropy and for
the denominator. t is a *joint* negative log-likelihood threshold, and both
r and a are one-coordinate allowances. -/
theorem IsPosterior.risk_iid_exp_le {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {n : ℕ} [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : Measure Θ} [IsProbabilityMeasure π] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hK : ∀ θ, K θ = sampleLaw (q θ) n)
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {L t b E s : ℝ} (hm : ENNReal.ofReal (Real.exp (-L)) ≤ π W)
    {δ c r a : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hd : δ ≤ 1) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hh : ∀ θ ∈ W, hellingerSq P (q θ) ≤ ENNReal.ofReal r)
    (hpower : ∀ θ ∈ W, tailPower P (q θ) c δ ≤ ENNReal.ofReal a)
    (hmargin : n * logMGFBudget c δ r a + b ≤ δ * t)
    (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-E)))
    (he : L + t + b + Real.log 4 ≤ E)
    (hsz : n * s + b ≤ E)
    (hcell : HasTestCover (sampleLaw P n) K (A ∩ S) (n*s) E) :
    (∫⁻ x, R x A ∂sampleLaw P n) ≤ 4 * ENNReal.ofReal (Real.exp (-b)) := by
  let m := (π W).toReal
  have hw : ENNReal.ofReal m = π W := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmass : Real.exp (-L) ≤ m := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rwa [hw]
  have hm0 := (Real.exp_pos _).trans_le hmass
  have hhalf : ENNReal.ofReal (m/2) + ENNReal.ofReal (m/2) = π W := by
    rw [← ENNReal.ofReal_add (half_pos hm0).le (half_pos hm0).le, add_halves, hw]
  refine hR.risk_exp_product_le (P := fun _ : Fin n => P) (fun θ _ => q θ) hA hW
    (fun θ _ => hK θ) (ENNReal.ofReal_pos.mpr (half_pos hm0)).ne'
    ENNReal.ofReal_ne_top hhalf hδ (z := fun _ => logMGFBudget c δ r a)
    (fun θ hθ _ => absolutelyContinuous_and_lintegral_le_of_power_tail hc hδ hd hr ha (hh θ hθ)
      (hpower θ hθ))
    ?_ ((add_le_add le_rfl hs).trans (offSieve_exp hmass he)) (hcell.testable hsz le_rfl)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hmargin

end NonparametricBayes

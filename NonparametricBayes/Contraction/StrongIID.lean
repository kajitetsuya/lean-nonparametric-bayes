/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ExponentialCover
public import NonparametricBayes.Contraction.Coupling
public import NonparametricBayes.Divergence.IIDContraction

/-! # Strong contraction with explicit exponential budgets
GV (2017), pp. 197–198, 230. The summability condition concerns the actual
remaining exponent after paying for evidence, prior mass, and testing.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- A vanishing positive log tail entails a vanishing power tail at the same cutoff. -/
theorem tailPower_zero_of_log {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    {c k : ℝ} (hc : 1 < c) (h : tailLogMoment P Q c k = 0) (δ : ℝ) :
    tailPower P Q c δ = 0 := by
  by_cases ha : P ≪ Q
  · rw [tailLogMoment_of_ac ha] at h
    rw [tailPower_of_ac ha]
    have he := (lintegral_eq_zero_iff
      (show Measurable (fun x => ENNReal.ofReal (llr P Q x ^ k)) by fun_prop)).mp h
    suffices hz : P.restrict (tailEvent P Q c) = 0 by simp [hz]
    apply Measure.measure_univ_eq_zero.mp
    have hf : ∀ᵐ _x ∂P.restrict (tailEvent P Q c), False := by
      filter_upwards [he, ae_restrict_mem (measurableSet_tailEvent P Q c)] with x hx hx'
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
        (llr_pos_of_mem_tailEvent hc hx') k)).ne' hx
    simpa [ae_iff] using hf
  · simp [tailLogMoment_of_not_ac ha] at h

/-- Strong contraction for dominated i.i.d. families on **any** joint coupling
of samples with the right row laws. The local power-tail condition is required
only on the witness. No additional high-order log-moment scaling is assumed. -/
theorem strong_iid_of_geometry {Ω Θ X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace X]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {π : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    {μ : Measure Ω} {Y : ∀ n : ℕ, Ω → Fin n → X}
    (hy : ∀ n, MeasurePreserving (Y n) μ (sampleLaw P n))
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hK : ∀ n θ, K n θ = sampleLaw (q θ) n)
    (hp : P ≪ M) (hq : ∀ θ, q θ ≪ M)
    (loss : Θ → ℝ≥0∞) (A S W : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {ε : ℕ → ℝ} {D B : ℝ} (hr : ∀ᶠ n in atTop, 0 < ε n)
    (hA : ∀ᶠ n in atTop, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss θ} ⊆ A n)
    {c δ : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hd : δ ≤ 1)
    (L t b r a : ℕ → ℝ)
    (hsum : Summable (fun n => Real.exp (-b n)))
    (hm : ∀ᶠ n in atTop, MeasurableSet (W n) ∧ ENNReal.ofReal (Real.exp (-L n)) ≤ π n (W n))
    (hl : ∀ᶠ n in atTop, 0 ≤ r n ∧ 0 ≤ a n ∧ ∀ θ ∈ W n,
      hellingerSq P (q θ) ≤ ENNReal.ofReal (r n) ∧
      tailPower P (q θ) c δ ≤ ENNReal.ofReal (a n))
    (hmargin : ∀ᶠ n in atTop, n * logMGFBudget c δ (r n) (a n) + b n ≤ δ * t n)
    (hs : ∀ᶠ n in atTop, π n ((S n)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(B*(n*ε n^2)))))
    (he : ∀ᶠ n in atTop, L n + t n + b n + Real.log 4 ≤ B*(n*ε n^2))
    (hsz : ∀ᶠ n in atTop, n*ε n^2 + b n ≤ B*(n*ε n^2))
    (hcov : ∀ᶠ n in atTop, HasCells (S n)
      (fun θ η => (hellingerSq (q θ) (q η)).toReal) (ε n ^ 2) (n * ε n ^ 2))
    (hsep : ∀ᶠ n in atTop, ∀ θ ∈ A n ∩ S n,
      6 * (B+1) * ε n ^ 2 ≤ (hellingerSq P (q θ)).toReal) :
    StrongContracts μ Y R (fun _ => loss) (fun n => ENNReal.ofReal (ε n)) := by
  refine strongContracts_of_eventual hy ?_ A ha hA (hsum.mul_left 4)
    (.of_forall fun _ => by positivity) ?_
  · filter_upwards [hr] with n hn
    exact ⟨ENNReal.ofReal_pos.mpr hn, ENNReal.ofReal_lt_top⟩
  filter_upwards [hm, hl, hmargin, hs, he, hsz, hcov, hsep] with n hw hx h₁ h₂ h₃ h₄ h₅ h₆
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  exact (hR n).risk_iid_exp_le q (hK n) (ha n) hw.1 hw.2 hc hδ hd hx.1 hx.2.1
    (fun θ hθ => (hx.2.2 θ hθ).1) (fun θ hθ => (hx.2.2 θ hθ).2)
    h₁ h₂ h₃ h₄ (hasTestCover_iid q (fun θ _ => hK n θ) hp (fun θ _ => hq θ) (sq_nonneg _) h₅ h₆)

end NonparametricBayes

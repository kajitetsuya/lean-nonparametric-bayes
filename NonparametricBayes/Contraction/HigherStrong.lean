/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.HigherRisk
public import NonparametricBayes.Contraction.MomentSummability
public import NonparametricBayes.Contraction.Coupling

/-! # Strong contraction from higher moments at the evidence radius
GV (2017), Theorem 8.9, pp. 197–198. The summable scale involves r,
not the potentially larger testing radius ε. Any coupling of the rows
with the prescribed marginals is allowed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

theorem strongContracts_iid_higher {Ω Θ X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace X]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (π n)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    {μ : Measure Ω} {Y : ∀ n : ℕ, Ω → Fin n → X}
    (hy : ∀ n, MeasurePreserving (Y n) μ (sampleLaw P n))
    (hR : ∀ n, IsPosterior (π n) (K n) (R n))
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (loss : Θ → ℝ≥0∞) (A S W : ℕ → Set Θ) (ha : ∀ n, MeasurableSet (A n))
    {ε r E : ℕ → ℝ} {D C k : ℝ} (hk : 2 ≤ k) (hc : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ ε n)
    (hA : ∀ᶠ n in atTop, {θ | ENNReal.ofReal D * ENNReal.ofReal (ε n) < loss θ} ⊆ A n)
    (hm : ∀ᶠ n : ℕ in atTop, MeasurableSet (W n) ∧
      ENNReal.ofReal (Real.exp (-(C*(n*(r n)^2)))) ≤ π n (W n))
    (hl : ∀ᶠ n in atTop, ∀ θ ∈ W n, K n θ = sampleLaw (q θ) n ∧
      InLogRegion P (q θ) k (ENNReal.ofReal ((r n)^2)) (ENNReal.ofReal ((r n)^k)))
    (hs : ∀ᶠ n : ℕ in atTop, π n (S n)ᶜ ≤ ENNReal.ofReal (Real.exp (-((C+3)*(n*(r n)^2)))))
    (ht : ∀ᶠ n : ℕ in atTop, (C+3)*(n*(ε n)^2) ≤ E n ∧
      HasTestCover (sampleLaw P n) (K n) (A n ∩ S n) (n*(ε n)^2) (E n))
    (hsum : Summable (fun n : ℕ => (Real.sqrt n * r n)^(-k))) :
    StrongContracts μ Y R (fun _ => loss) (fun n => ENNReal.ofReal (ε n)) := by
  have h1 := evidence_exp_summable (by linarith : 0 ≤ k) (hr.mono fun _ h => h.1) hsum
  have h2 := (h1.mul_left 3).add (hsum.mul_left (productMomentConstant k))
  refine strongContracts_of_eventual hy ?_ A ha hA h2 ?_ ?_
  · filter_upwards [hr] with n hn
    exact ⟨ENNReal.ofReal_pos.mpr (hn.1.trans_le hn.2), ENNReal.ofReal_lt_top⟩
  · filter_upwards [hr] with n hn
    have h := productMomentConstant_pos k
    have h' := hn.1
    positivity
  filter_upwards [hr,hm,hl,hs,ht,eventually_gt_atTop 0] with n hnr hn hl' hs' ht' hn'
  exact (hR n).risk_iid_higher_le q (ha n) hn.1 (fun θ hθ => (hl' θ hθ).1)
    hn' hnr.1 hk hc (pow_le_pow_left₀ hnr.1.le hnr.2 2) hn.2
    (fun θ hθ => (hl' θ hθ).2) hs' ht'.1 ht'.2

end NonparametricBayes

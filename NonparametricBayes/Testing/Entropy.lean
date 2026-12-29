/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ProductRisk

/-!
# Entropy and local tests for varying experiments

GV (2017), Theorem 8.9, pp. 197–198. Use a cover of arbitrary cells, including
the option of testing the entire alternative with one test. Local tests are
required only on the bad part of each cell. No separability of the loss is needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- The number of cells is at most exp(H). Both local errors are at most exp(-E).
The definition uses ordinary finite sets of indices, including an empty one. -/
def HasTestCover {X Θ : Type*} [MeasurableSpace X] (P : Measure X)
    (K : Θ → Measure X) (A : Set Θ) (H E : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Set Θ), (n : ℝ) ≤ Real.exp H ∧
    (∀ θ ∈ A, ∃ j, θ ∈ U j) ∧ ∀ j, Testable P K (A ∩ U j)
      (ENNReal.ofReal (Real.exp (-E))) (ENNReal.ofReal (Real.exp (-E)))

/-- Pay entropy only on the type I error, preserving the local miss exponent. -/
theorem HasTestCover.testable {X Θ : Type*} [MeasurableSpace X] {P : Measure X}
    {K : Θ → Measure X} {A : Set Θ} {H E b B : ℝ}
    (h : HasTestCover P K A H E) (h₁ : H + b ≤ E) (h₂ : B ≤ E) :
    Testable P K A (ENNReal.ofReal (Real.exp (-b))) (ENNReal.ofReal (Real.exp (-B))) := by
  obtain ⟨n, U, hn, hc, hl⟩ := h
  obtain ⟨φ, hm, hr, ha, hb⟩ := testable_of_cover U hc
    (fun _ => ENNReal.ofReal (Real.exp (-E))) hl
  refine ⟨φ, hm, hr, ha.trans ?_, fun θ hθ => (hb θ hθ).trans ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right hn (Real.exp_pos (-E)).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg h₂))

/-- General testing-and-entropy contraction. One can take t = n times the
squared prior radius, L = C t, H = n times the squared testing radius, and
b = t in the probability part of GV Theorem 8.9. A smaller diverging b also
suffices. The hierarchy of the two radii is replaced by explicit inequalities. -/
theorem contracts_of_test_covers {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (π i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {loss : ∀ i, Θ i → ℝ≥0∞} {rate : ι → ℝ≥0∞} {C : ℝ}
    (hr : ∀ᶠ i in l, rate i ∈ Ioo 0 ∞)
    (A S W : ∀ i, Set (Θ i)) (hA : ∀ i, MeasurableSet (A i))
    (hsub : ∀ᶠ i in l, {θ | ENNReal.ofReal C * rate i < loss i θ} ⊆ A i)
    (H E L t b : ι → ℝ) (ht : Tendsto t l atTop) (hb : Tendsto b l atTop)
    (hprior : ∀ᶠ i in l, MeasurableSet (W i) ∧ ENNReal.ofReal (Real.exp (-(L i))) ≤ π i (W i))
    (hm : ∀ᶠ i in l, ∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ),
      (kl (P i) (K i θ)).toReal ≤ t i ∧
      centeredLogMoment (P i) (K i θ) 2 hf ≤ ENNReal.ofReal (t i))
    (hs : ∀ᶠ i in l, π i ((S i)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(L i + t i + t i + b i))))
    (hc : ∀ᶠ i in l, HasTestCover (P i) (K i) (A i ∩ S i) (H i) (E i))
    (hsize : ∀ᶠ i in l, H i + b i ≤ E i)
    (hmiss : ∀ᶠ i in l, L i + t i + t i + b i ≤ E i) :
    Contracts l P R loss rate := by
  have hα : Tendsto (fun i => ENNReal.ofReal (Real.exp (-(b i)))) l (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hb)
  refine contracts_of_budget_bound hr A hA hsub hα ht hb ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hprior, hm, hs, hc, hsize, hmiss]
    with i hti hi hwi hsi hci h₁ h₂
  exact (hR i).risk_le_of_budgets (hA i) hi.1 hti hi.2 hwi hsi (hci.testable h₁ h₂)

end NonparametricBayes

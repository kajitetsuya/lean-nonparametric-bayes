/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ProductMoments
public import NonparametricBayes.Contraction.Budget

/-!
# Contraction from independent coordinate budgets

GV (2017), §§8.2–8.3.1, pp. 196–209. The number of coordinates and their laws
can change with the experiment. Independence of candidate observations is used
on the prior witness only.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- A coordinatewise alternative to GV (8.19). Each pair is controlled
separately. A sum of centered log variances replaces the joint raw moment. -/
theorem exists_product_information {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {u v : ι → ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∑ i, u i ≤ ENNReal.ofReal t) (hv : ∑ i, v i ≤ ENNReal.ofReal t)
    (h : ∀ i, InKLRegion (P i) (Q i) (u i) (v i)) :
    ∃ hf : FiniteKL (Measure.pi P) (Measure.pi Q),
      (kl (Measure.pi P) (Measure.pi Q)).toReal ≤ t ∧
      centeredLogMoment (Measure.pi P) (Measure.pi Q) 2 hf ≤ ENNReal.ofReal t := by
  obtain ⟨hf, hkl, hvar⟩ := exists_kl_le_sum h
  exact ⟨hf, (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl.trans hu)).trans
    (ENNReal.toReal_ofReal ht).le, hvar.trans hv⟩

/-- Joint risk controlled entirely by coordinate Hellinger and log-tail inputs
on W, plus the prior masses and a sieve test. No product structure is needed
outside W. Compare GV Theorem 8.23, p. 209 and Kaji (2026), Theorem 2. -/
theorem IsPosterior.risk_le_of_product_tails {ι Θ : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (∀ i, X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : Measure Θ} [IsProbabilityMeasure π] {K : Kernel Θ (∀ i, X i)} [IsMarkovKernel K]
    {R : Kernel (∀ i, X i) Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    (q : Θ → ∀ i, Measure (X i)) [∀ θ i, IsProbabilityMeasure (q θ i)]
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    (hK : ∀ θ ∈ W, K θ = Measure.pi (q θ))
    {t L b : ℝ} (ht : 0 < t) (hm : ENNReal.ofReal (Real.exp (-L)) ≤ π W)
    {c : ι → ℝ} {r a u v : ι → ℝ≥0∞} (hc : ∀ i, 1 < c i)
    (hh : ∀ θ ∈ W, ∀ i, hellingerSq (P i) (q θ i) ≤ r i)
    (htail : ∀ θ ∈ W, ∀ i, tailLogMoment (P i) (q θ i) (c i) 2 ≤ a i)
    (hu : ∀ i, ENNReal.ofReal (klUpperCoeff (c i)) * r i +
      ENNReal.ofReal (Real.log (c i))⁻¹ * a i < u i)
    (hv : ∀ i, ENNReal.ofReal (variationUpperCoeff (c i) 2) * r i + a i < v i)
    (hsu : ∑ i, u i ≤ ENNReal.ofReal t) (hsv : ∑ i, v i ≤ ENNReal.ofReal t)
    {α : ℝ≥0∞} (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-(L+t+t+b))))
    (htest : Testable (Measure.pi P) K (A ∩ S) α (ENNReal.ofReal (Real.exp (-(L+t+t+b))))) :
    (∫⁻ x, R x A ∂Measure.pi P) ≤
      α + ENNReal.ofReal (2/t) + ENNReal.ofReal (4 * Real.exp (-b)) := by
  refine hR.risk_le_of_budgets hA hW ht hm ?_ hs htest
  intro θ hθ
  have hinfo := exists_product_information (P := P) (Q := q θ) ht.le hsu hsv fun i =>
    inKLRegion_of_tail (hc i) (hh θ hθ i) (htail θ hθ i) (hu i) (hv i)
  unfold centeredLogMoment at hinfo ⊢
  rw [hK θ hθ]
  exact hinfo

/-- Contraction along any filter follows from the preceding risk bound with
vanishing test size and diverging information budget and exponent margin.
Only an eventual measurable envelope of the bad alternatives is needed. -/
theorem contracts_of_budget_bound {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)}
    {loss : ∀ i, Θ i → ℝ≥0∞} {rate α : ι → ℝ≥0∞} {t b : ι → ℝ} {C : ℝ}
    (hr : ∀ᶠ i in l, rate i ∈ Ioo 0 ∞)
    (A : ∀ i, Set (Θ i)) (hA : ∀ i, MeasurableSet (A i))
    (hsub : ∀ᶠ i in l, {θ | ENNReal.ofReal C * rate i < loss i θ} ⊆ A i)
    (hα : Tendsto α l (𝓝 0)) (ht : Tendsto t l atTop) (hb : Tendsto b l atTop)
    (hrisk : ∀ᶠ i in l, (∫⁻ x, R i x (A i) ∂P i) ≤
      α i + ENNReal.ofReal (2/t i) + ENNReal.ofReal (4 * Real.exp (-b i))) :
    Contracts l P R loss rate := by
  have h₁ : Tendsto (fun i => ENNReal.ofReal (2/t i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht)
  have h₂ : Tendsto (fun i => ENNReal.ofReal (4 * Real.exp (-b i))) l (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hb).const_mul 4)
  have hlim := (hα.add h₁).add h₂
  rw [zero_add, zero_add] at hlim
  apply contracts_of_fixed (C := C) hr
  refine Rejects.mono (A := A) (rejects_of_mean hA ?_) hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) hrisk

end NonparametricBayes

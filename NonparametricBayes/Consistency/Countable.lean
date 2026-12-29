/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Separation
public import NonparametricBayes.Contraction.Rates
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Rejection of countable unions under predictive domination

A countable-alternative route to consistency, related to GV (2017), §§6.1 and
6.4, pp. 123–126 and 138–139. No common exponent is needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

/-- Expected posterior mass under a dominated truth is controlled by prior mass.
An exact observational fiber of positive mass is one sufficient condition. -/
theorem IsPosterior.mean_le_prior {X Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
    {R : Kernel X Θ} [IsMarkovKernel R] (h : IsPosterior π K R)
    {P : Measure X} {m : ℝ≥0∞} (hm : m ≠ 0) (ht : m ≠ ∞)
    (hd : m • P ≤ K ∘ₘ π) {A : Set Θ} (ha : MeasurableSet A) :
    (∫⁻ x, R x A ∂P) ≤ m⁻¹ * π A := by
  have htest : Testable P K A 0 1 := by
    refine ⟨fun _ => 0, measurable_const, fun _ => bot_le, by simp, fun θ _ => ?_⟩
    simp
  simpa using h.risk_le_of_domination hm ht hd ha htest

/-- A summable envelope for individual risks permits countable aggregation.
The observations may live on a different space at each stage. -/
theorem mean_iUnion_tendsto_zero {Θ I : Type*} [MeasurableSpace Θ] [Countable I]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P : ∀ n, Measure (X n)) (R : ∀ n, Kernel (X n) Θ)
    (A : I → Set Θ) (ha : ∀ i, MeasurableSet (A i))
    (u : I → ℝ≥0∞) (hu : (∑' i, u i) ≠ ∞)
    (hdom : ∀ n i, (∫⁻ x, R n x (A i) ∂P n) ≤ u i)
    (hlim : ∀ i, Tendsto (fun n => ∫⁻ x, R n x (A i) ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, R n x (⋃ i, A i) ∂P n) atTop (𝓝 0) := by
  let _ : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let g := fun n i => ∫⁻ x, R n x (A i) ∂P n
  have hg : Tendsto (fun n => ∫⁻ i, g n i ∂Measure.count) atTop
      (𝓝 (∫⁻ _i : I, (0 : ℝ≥0∞) ∂Measure.count)) :=
    tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) (F := g) u
      (fun _ => measurable_of_countable _) (fun n => .of_forall (hdom n))
      (by rwa [lintegral_count]) (.of_forall hlim)
  rw [lintegral_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  rw [lintegral_count]
  calc
    _ ≤ ∫⁻ x, ∑' i, R n x (A i) ∂P n := lintegral_mono fun x => measure_iUnion_le A
    _ = _ := lintegral_tsum fun i => ((R n).measurable_coe (ha i)).aemeasurable

/-- A countable disjoint union of individually rejected sets is rejected if
one positive multiple of the truth lies below each prior predictive law. -/
theorem rejects_iUnion_of_domination {Θ I : Type*} [MeasurableSpace Θ] [Countable I]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {π : Measure Θ} [IsFiniteMeasure π] (P : ∀ n, Measure (X n))
    {K : ∀ n, Kernel Θ (X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (X n) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (K n) (R n))
    {m : ℝ≥0∞} (hm : m ≠ 0) (ht : m ≠ ∞) (hd : ∀ n, m • P n ≤ K n ∘ₘ π)
    (A : I → Set Θ) (ha : ∀ i, MeasurableSet (A i)) (hs : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hlim : ∀ i, Tendsto (fun n => ∫⁻ x, R n x (A i) ∂P n) atTop (𝓝 0)) :
    Rejects atTop P R (fun _ => ⋃ i, A i) := by
  apply rejects_of_mean (fun _ => MeasurableSet.iUnion ha)
  apply mean_iUnion_tendsto_zero P R A ha (fun i => m⁻¹ * π (A i)) _
    (fun n i => (hR n).mean_le_prior hm ht (hd n) (ha i)) hlim
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hs ha]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm) (measure_ne_top _ _)

/-- A countable collection of observational fibers is rejected under i.i.d.
sampling when every fiber law differs from the truth. The prior needs positive
mass on the true fiber. There is no uniform gap or tail rate assumption.
Compare GV (2017), pp. 138–139. -/
theorem rejects_countable_iid {Θ I X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Countable I] (P : Measure X) [IsProbabilityMeasure P]
    (q : I → Measure X) [∀ i, IsProbabilityMeasure (q i)]
    {π : Measure Θ} [IsFiniteMeasure π]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (K n) (R n))
    {W : Set Θ} (hW : MeasurableSet W) (hm : π W ≠ 0)
    (hw : ∀ n θ, θ ∈ W → K n θ = Measure.pi (fun _ : Fin n => P))
    (A : I → Set Θ) (ha : ∀ i, MeasurableSet (A i))
    (hs : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hK : ∀ n i θ, θ ∈ A i → K n θ = Measure.pi (fun _ : Fin n => q i))
    (hne : ∀ i, P ≠ q i) :
    Rejects atTop (fun n => Measure.pi (fun _ : Fin n => P)) R (fun _ => ⋃ i, A i) := by
  have hd := fun n => predictive_dominates_le_of_fiber (π := π) hW (hw n)
  refine rejects_iUnion_of_domination _ hR hm (measure_ne_top π W) hd A ha hs ?_
  intro i
  let c := 1 + (π W)⁻¹ * π (A i)
  have hcf : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm) (measure_ne_top _ _)⟩
  have hpow : Tendsto (fun n : ℕ => ENNReal.ofReal (affinity P (q i) ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (affinity_nonneg P (q i)) (affinity_lt_one (hne i)))
  have hlim := ENNReal.Tendsto.mul (tendsto_const_nhds (x := c)) (Or.inr ENNReal.zero_ne_top)
    hpow (Or.inr hcf)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  let b := ENNReal.ofReal (affinity P (q i) ^ n)
  have ht : Testable (Measure.pi (fun _ : Fin n => P)) (K n) (A i) b b := by
    have htest := testable_of_finite_laws (Measure.pi (fun _ : Fin n => P))
      (K := K n) (A := A i) (fun _ : Unit => Measure.pi (fun _ : Fin n => q i))
      (fun θ hθ => ⟨(), hK n i θ hθ⟩) (b := affinity P (q i) ^ n)
      (fun _ => by rw [affinity_pi_eq]; simp)
    simpa [b] using htest
  apply ((hR n).risk_le_of_domination hm (measure_ne_top π W) (hd n) (ha i) ht).trans
  change b + _ ≤ c * b
  unfold c
  rw [add_mul, one_mul, mul_assoc, mul_comm (π (A i))]

end NonparametricBayes

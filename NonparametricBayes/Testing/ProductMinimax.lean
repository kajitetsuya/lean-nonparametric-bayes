/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.TensorHull
public import NonparametricBayes.Testing.MinimaxBound

/-! # Weighted tests for products of convexified alternatives
GV (2017), Corollary D.7, p. 539. The transform order may be chosen
anywhere in (0,1), and the factors may have unequal finite mass.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

theorem powerIntegral_real_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : X → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hn : ∀ x, 0 ≤ p x) (hk : ∀ᵐ x ∂μ, 0 ≤ q x) {a b C : ℝ} (hC : 0 ≤ C)
    (h : powerIntegral μ p q a b ≤ ENNReal.ofReal C) :
    (∫ x, (p x)^a * (q x)^b ∂μ) ≤ C := by
  have hm : AEStronglyMeasurable (fun x => (p x)^a * (q x)^b) μ :=
    ((hp.aemeasurable.pow_const a).mul (hq.aemeasurable.pow_const b)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (hk.mono fun x hx => mul_nonneg (Real.rpow_nonneg (hn x) a) (Real.rpow_nonneg hx b)) hm]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_) (ENNReal.toReal_ofReal hC).le
  exact le_trans (le_of_eq (lintegral_congr fun x =>
    ENNReal.ofReal_mul (Real.rpow_nonneg (hn x) a))) h

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

theorem rpow_mul_rpow_mem_attainableRisks (μ P : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasure (P i)] (hp : ∀ i, P i ≪ μ i)
    {S : ∀ i, Set (Measure (X i))} (hf : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q)
    (hq : ∀ i, ∀ Q ∈ S i, Q ≪ μ i)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo (0:ℝ) 1)
    {U : ι → ℝ} (hu : ∀ i, 0 ≤ U i)
    (h : ∀ i, ∀ g ∈ convexHull ℝ (riskDensity (μ i) '' S i),
      powerIntegral (μ i) (riskDensity (μ i) (P i)) g t (1-t) ≤ ENNReal.ofReal (U i)) :
    a^t * b^(1-t) * (∏ i, U i) ∈ attainableRisks (Measure.pi P) (tensorLaws S) a b := by
  have h1 : ∀ Q ∈ tensorLaws S, IsFiniteMeasure Q := by
    rintro _ ⟨Q,hQ,rfl⟩
    have : ∀ i, IsFiniteMeasure (Q i) := fun i => hf i _ (hQ i (mem_univ i))
    infer_instance
  have h2 : ∀ Q ∈ tensorLaws S, Q ≪ Measure.pi μ := by
    rintro _ ⟨Q,hQ,rfl⟩
    have : ∀ i, SigmaFinite (Q i) := fun i => by
      have := hf i _ (hQ i (mem_univ i))
      infer_instance
    exact absolutelyContinuous_pi_sigma fun i => hq i _ (hQ i (mem_univ i))
  apply rpow_mem_attainableRisks (absolutelyContinuous_pi_sigma hp) h1 h2 ha hb ht
  intro q hh
  have h3 : ∀ i, ∀ Q ∈ S i, SigmaFinite Q := by
    intro i Q hQ
    have := hf i Q hQ
    infer_instance
  refine powerIntegral_real_le Measure.integrable_toReal_rnDeriv
    (integrable_hull (risk_image_integrable h1) hh) (fun _ => ENNReal.toReal_nonneg)
    (nonneg_hull (risk_image_nonneg _ _) hh) (Finset.prod_nonneg fun i _ => hu i) ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hu i)]
  exact tensor_hull_bound μ P hp h3 hq (sub_pos.mpr ht.2) h hh

end NonparametricBayes

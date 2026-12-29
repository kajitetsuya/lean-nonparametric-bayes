/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.DominatedMinimax

/-! # Minimax risk in any original sigma-finite reference
GV (2017), Proposition D.1, pp. 533–534. Convex combinations of
Radon–Nikodym versions commute with reference change up to null sets.
-/
@[expose] public section
open MeasureTheory Filter Set
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ R P Q : Measure X}
    {S : Set (Measure X)} {a b u : ℝ}
    [SigmaFinite μ] [IsFiniteMeasure R]

theorem ae_riskDensity_eq_riskDensity [IsFiniteMeasure Q] (h : Q ≪ R) :
    ∀ᵐ x ∂μ, riskDensity μ Q x = riskDensity μ R x * riskDensity R Q x := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) h] with x hx
  simp only [Pi.mul_apply] at hx
  rw [riskDensity,riskDensity,riskDensity,← hx,ENNReal.toReal_mul,mul_comm]

theorem exists_mem_convexHull_real_image (hf : ∀ Q ∈ S, IsFiniteMeasure Q) (hq : ∀ Q ∈ S, Q ≪ R)
    {q : X → ℝ} (h : q ∈ convexHull ℝ (riskDensity R '' S)) :
    ∃ q' ∈ convexHull ℝ (riskDensity μ '' S), ∀ᵐ x ∂μ, q' x = riskDensity μ R x * q x := by
  let T := {f : X → ℝ | ∃ g ∈ convexHull ℝ (riskDensity μ '' S),
    ∀ᵐ x ∂μ, g x = riskDensity μ R x * f x}
  suffices convexHull ℝ (riskDensity R '' S) ⊆ T from this h
  apply convexHull_min
  · rintro _ ⟨Q,hQ,rfl⟩
    let := hf Q hQ
    exact ⟨_,subset_convexHull ℝ _ ⟨Q,hQ,rfl⟩,ae_riskDensity_eq_riskDensity (hq Q hQ)⟩
  rintro f ⟨f',hf',hu⟩ g ⟨g',hg',hv⟩ c d hc hd he
  refine ⟨_,(convex_convexHull ℝ _) hf' hg' hc hd he,?_⟩
  filter_upwards [hu,hv] with x hx hy
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,hy]
  ring

variable [IsFiniteMeasure P]

theorem overlap_transfer_eq (hp : P ≪ R) (hr : R ≪ μ)
    {q q' : X → ℝ} (h : ∀ᵐ x ∂μ, q' x = riskDensity μ R x * q x) (a b : ℝ) :
    densityOverlap R (riskDensity R P) q a b = densityOverlap μ (riskDensity μ P) q' a b := by
  rw [densityOverlap,densityOverlap,← integral_toReal_rnDeriv_mul hr]
  apply integral_congr_ae
  filter_upwards [ae_riskDensity_eq_riskDensity (μ := μ) hp,h] with x hx hy
  rw [hx,hy,mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
  unfold riskDensity
  congr 1 <;> ring

theorem mem_attainableRisks_iff_densityOverlap_le (hp : P ≪ μ) (hf : ∀ Q ∈ S, IsFiniteMeasure Q)
    (hq : ∀ Q ∈ S, Q ≪ μ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u ∈ attainableRisks P S a b ↔
    ∀ q ∈ convexHull ℝ (riskDensity μ '' S), densityOverlap μ (riskDensity μ P) q a b ≤ u := by
  constructor
  · rw [attainableRisks_eq hp hf hq]
    rintro ⟨φ,hm,hu,ht⟩ q hq'
    have hi := risk_image_integrable (μ := μ) hf
    exact (densityOverlap_le_risk hm hu Measure.integrable_toReal_rnDeriv
      (integrable_hull hi hq') a b).trans (densityRisk_le hi hm hu ht hq')
  intro h
  obtain ⟨R',hR,hpR,hr,hQ⟩ := exists_testing_reference hp hq
  have hpr := Measure.absolutelyContinuous_of_le hpR
  have hu : ∀ᵐ x ∂R', riskDensity R' P x ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hpR] with x hx
    simpa [riskDensity] using ENNReal.toReal_mono ENNReal.one_ne_top hx
  rw [attainableRisks_eq hpr hf hQ]
  apply (densityRisk_threshold_iff Measure.integrable_toReal_rnDeriv hu
    (risk_image_integrable hf) (risk_image_nonneg R' S) ha hb).mpr
  intro q hq'
  obtain ⟨q',hq'',he⟩ := exists_mem_convexHull_real_image (μ := μ) hf hQ hq'
  exact (overlap_transfer_eq hpr hr he a b).trans_le (h q' hq'')

end NonparametricBayes

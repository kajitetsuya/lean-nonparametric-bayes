/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.MinimaxReference

/-! # Exact dominated testing risk and a uniform affinity criterion
GV (2017), Proposition D.1 and (D.3), pp. 533–534. The supremum of
weighted overlaps is always bounded. The Hellinger upper bound is
formulated with an arbitrary uniform majorant, allowing families with
unbounded total masses.
-/
@[expose] public section
open MeasureTheory Filter Set
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ P : Measure X}
    {S : Set (Measure X)} {a b t C : ℝ}
    [SigmaFinite μ] [IsFiniteMeasure P]

theorem isLeast_attainableRisks (hp : P ≪ μ) (hf : ∀ Q ∈ S, IsFiniteMeasure Q)
    (hq : ∀ Q ∈ S, Q ≪ μ) (hs : S.Nonempty) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast (attainableRisks P S a b)
      (sSup ((fun q => (a * P.real univ + b * (∫ x, q x ∂μ) -
        ∫ x, |a*riskDensity μ P x - b*q x| ∂μ)/2) ''
          convexHull ℝ (riskDensity μ '' S))) := by
  let T := convexHull ℝ (riskDensity μ '' S)
  let v := fun q : X → ℝ => (a * P.real univ + b * (∫ x, q x ∂μ) -
        ∫ x, |a*riskDensity μ P x - b*q x| ∂μ)/2
  have hi : Integrable (riskDensity μ P) μ := Measure.integrable_toReal_rnDeriv
  have hj (q : X → ℝ) (h : q ∈ T) : Integrable q μ :=
    integrable_hull (risk_image_integrable hf) h
  have he (q : X → ℝ) (h : q ∈ T) : densityOverlap μ (riskDensity μ P) q a b = v q := by
    rw [densityOverlap_L1_eq hi (hj q h)]
    unfold v riskDensity
    rw [Measure.integral_toReal_rnDeriv hp]
  have hne : T.Nonempty := (hs.image _).mono (subset_convexHull _ _)
  have hu : BddAbove (v '' T) := by
    refine ⟨a * ∫ x, riskDensity μ P x ∂μ,?_⟩
    rintro _ ⟨q,h,rfl⟩
    rw [← he q h,densityOverlap_deficit_eq hi (hj q h)]
    exact sub_le_self _ (integral_nonneg fun _ => le_max_right _ _)
  change IsLeast _ (sSup (v '' T))
  constructor
  · apply (mem_attainableRisks_iff_densityOverlap_le hp hf hq ha hb).mpr
    intro q h
    rw [he q h]
    exact le_csSup hu ⟨q,h,rfl⟩
  intro u ht
  refine csSup_le (hne.image v) ?_
  rintro _ ⟨q,h,rfl⟩
  rw [← he q h]
  exact (mem_attainableRisks_iff_densityOverlap_le hp hf hq ha hb).mp ht q h

theorem rpow_mem_attainableRisks (hp : P ≪ μ) (hf : ∀ Q ∈ S, IsFiniteMeasure Q)
    (hq : ∀ Q ∈ S, Q ≪ μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : ∀ q ∈ convexHull ℝ (riskDensity μ '' S),
      (∫ x, (riskDensity μ P x)^t * (q x)^(1-t) ∂μ) ≤ C) :
    a^t * b^(1-t) * C ∈ attainableRisks P S a b := by
  apply (mem_attainableRisks_iff_densityOverlap_le hp hf hq ha hb).mpr
  intro q hq'
  have hi : Integrable (riskDensity μ P) μ := Measure.integrable_toReal_rnDeriv
  have hn : ∀ᵐ x ∂μ, 0 ≤ riskDensity μ P x := Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hj := integrable_hull (risk_image_integrable hf) hq'
  have hk := nonneg_hull (risk_image_nonneg μ S) hq'
  refine (densityOverlap_le hi hj hn hk ha hb ht).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h q hq')
  filter_upwards [hn,hk] with x hx hy
  exact geometricKernel_eq hx hy ht

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.DensityRisk
public import NonparametricBayes.Divergence.GeometricKernel

/-! # Hellinger bounds on the weighted simple testing risk
GV (2017), Proposition D.1, pp. 533–534. Include zero weights,
vanishing densities, and the limiting common-support endpoints.
-/
@[expose] public section
open MeasureTheory Set Real
namespace NonparametricBayes

theorem min_le_geometricKernel {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) : min p q ≤ geometricKernel p q t := by
  rcases hp.eq_or_lt with e|h
  · exact (min_le_left _ _).trans (e.ge.trans (geometricKernel_nonneg _ _ _))
  rcases hq.eq_or_lt with e|k
  · exact (min_le_right _ _).trans (e.ge.trans (geometricKernel_nonneg _ _ _))
  have hm := lt_min h k
  rw [geometricKernel,ite_eq_left ⟨h,k⟩,← Real.log_le_iff_le_exp hm]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hm (min_le_left p q)) ht.1,
    mul_le_mul_of_nonneg_left (Real.log_le_log hm (min_le_right p q)) (sub_nonneg.mpr ht.2)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ} {a b t : ℝ}

theorem integrable_geometricKernel (hp : Integrable p μ) (hq : Integrable q μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ p x) (hk : ∀ᵐ x ∂μ, 0 ≤ q x)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => geometricKernel (p x) (q x) t) μ := by
  have hm := measurable_geometricKernel hp.aestronglyMeasurable.measurable_mk
    hq.aestronglyMeasurable.measurable_mk t
  have he : AEStronglyMeasurable (fun x => geometricKernel (p x) (q x) t) μ := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hp.aestronglyMeasurable.ae_eq_mk,hq.aestronglyMeasurable.ae_eq_mk]
      with x hx hy
    simp only [hx,hy]
  refine (hp.add hq).mono' he ?_
  filter_upwards [hn,hk] with x hx hy
  rw [Real.norm_of_nonneg (geometricKernel_nonneg _ _ _)]
  exact geometricKernel_le hx hy ht

theorem densityOverlap_transform (hp : Integrable p μ) (hq : Integrable q μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ p x) (hk : ∀ᵐ x ∂μ, 0 ≤ q x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo (0:ℝ) 1) :
    densityOverlap μ p q a b ≤
      a^t * b^(1-t) * ∫ x, geometricKernel (p x) (q x) t ∂μ := by
  have hu := Ioo_subset_Icc_self ht
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_density_min hp hq a b)
    ((integrable_geometricKernel hp hq hn hk hu).const_mul _) ?_
  filter_upwards [hn,hk] with x hx hy
  refine (min_le_geometricKernel (mul_nonneg ha hx) (mul_nonneg hb hy) hu).trans_eq ?_
  rw [geometricKernel_eq (mul_nonneg ha hx) (mul_nonneg hb hy) ht,
    geometricKernel_eq hx hy ht,Real.mul_rpow ha hx,Real.mul_rpow hb hy]
  ring

end NonparametricBayes

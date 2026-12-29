/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.AnchoredDensity

/-! # Lower rates for log-Gaussian densities
GV (2017), Theorem 11.21, pp. 321–322. A measurable
anchored ball covers the uniform density event, even if
the data space has no countable generating family.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure E} [IsGaussian μ] {w : E} {F : E → X → ℝ} {T : E →L[ℝ] V}

theorem gaussian_anchor_nontrivial_ne (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (h : t ≤ gaussianConcentration (μ.map T) (T w) d) :
    μ ≠ Measure.dirac 0 := by
  have hu := anchor_prior_mass_le hc hw T hd h
  intro hz
  rw [hz] at hw hu
  rw [dirac_center hw,Measure.dirac_apply' _ (T.measurable measurableSet_ball),
    indicator_of_mem (show (0:E) ∈ T ⁻¹' ball (T 0) d from mem_ball_self hd),Pi.one_apply] at hu
  exact (exp_lt_one_iff.mpr (neg_neg_of_pos ht)).not_ge (ENNReal.one_le_ofReal.mp hu)

/-- Lower bound via an arbitrary continuous linear image of the
prior. No inverse continuity of the whole density model is required. -/
theorem LogField.reject_image (h : LogField ν F)
    {K : ∀ n : ℕ, Kernel E (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) E} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior μ (K n) (R n))
    (hK : ∀ n y, K n y = sampleLaw (exponentialLaw ν (F y)) n)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support) {r δ : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hφ : ∀ᶠ n in atTop, gaussianConcentration μ w (r n) ≤ n*(r n)^2)
    (hd : ∀ᶠ n in atTop, 0 < δ n)
    (hψ : ∀ᶠ n in atTop, 100*(n*(r n)^2) ≤ gaussianConcentration (μ.map T) (T w) (δ n)) :
    Tendsto δ atTop (𝓝 0) ∧ Rejects atTop (fun n => sampleLaw (exponentialLaw ν (F w)) n) R
      (fun n => T ⁻¹' ball (T w) (δ n)) := by
  have hne : μ ≠ Measure.dirac 0 := by
    obtain ⟨n,⟨⟨hn,hn'⟩,hi⟩,hj⟩ :=
      (((hr.and hd).and hψ).and (eventually_gt_atTop 0)).exists
    exact gaussian_anchor_nontrivial_ne hc hw hn' (by positivity) hi
  have ht := tendsto_gaussian_information hc hne hw hr hφ
  have hu : Tendsto (fun n => n*(25*(r n)^2)) atTop atTop := by
    refine (ht.const_mul_atTop (by norm_num : (0:ℝ) < 25)).congr fun n => ?_
    ring
  have hp : ∀ y, IsProbabilityMeasure (exponentialLaw ν (F y)) :=
      h.isProbabilityMeasure_exponentialLaw
  refine ⟨tendsto_gaussian_radius (gaussian_map_center hc T) (continuous_image_support hw T)
    hd (ht.const_mul_atTop (by norm_num : (0:ℝ) < 100)) hψ,?_⟩
  refine rejects_of_mean (fun _ => T.measurable measurableSet_ball) (tendsto_quadratic hu ?_)
  filter_upwards [hr,hφ,hd,hψ,hu.eventually (eventually_gt_atTop 0)]
    with n hn hφ' hd' hψ' hi
  refine (hR n).gaussian_iid_rare_le (q := fun y => exponentialLaw ν (F y)) (hK n)
    hc hw hn (by positivity) hi (by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (r n))])
    (h.inKLRegion_exponentialLaw w hn) (T.measurable measurableSet_ball) ?_
  rw [show 4*(n*(25*(r n)^2)) = 100*(n*(r n)^2) by ring]
  exact anchor_prior_mass_le hc hw T hd' hψ'

theorem LogField.gaussian_lower (h : LogField ν F)
    {K : ∀ n : ℕ, Kernel E (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) E} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior μ (K n) (R n))
    (hK : ∀ n y, K n y = sampleLaw (exponentialLaw ν (F y)) n)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    {a : X} (ha : IsAnchor F a T) {B : ℝ} (hb : ∀ x, -B ≤ F w x)
    {r δ : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hφ : ∀ᶠ n in atTop, gaussianConcentration μ w (r n) ≤ n*(r n)^2)
    (hd : ∀ᶠ n in atTop, 0 < δ n)
    (hψ : ∀ᶠ n in atTop, 100*(n*(r n)^2) ≤ gaussianConcentration (μ.map T) (T w) (δ n)) :
    ∃ m : ℝ, 0 < m ∧ Rejects atTop (fun n => sampleLaw (exponentialLaw ν (F w)) n) R
      (fun n => densityNeighborhood ν F w (m*δ n)) := by
  obtain ⟨k,hk,hp⟩ := exists_two_mul_le_fieldDensity ν hb
  obtain ⟨hz,hu⟩ := h.reject_image hR hK hc hw hr hφ hd hψ
  refine ⟨k/4,by positivity,hu.mono ?_⟩
  filter_upwards [hd,hz.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  exact ha.density_subset hk hp hn hn'.le

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.LogField

/-! # The upper rate for log-Gaussian density priors
GV (2017), Theorem 11.21, pp. 321–322. The expected posterior
mass vanishes at a fixed multiple. Include the point prior and
arbitrary measurable observation spaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem IsPosterior.dirac_risk_eq_zero {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {w : Θ} {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior (Measure.dirac w) K R) {A : Set Θ}
    (ha : MeasurableSet A) (hw : w ∉ A) : (∫⁻ x, R x A ∂K w) = 0 := by
  have hd : (1:ℝ≥0∞) • K w ≤ K ∘ₘ Measure.dirac w := by
    rw [one_smul]
    exact (Measure.dirac_bind K.measurable w).symm.le
  have he := hR.mean_le_prior one_ne_zero ENNReal.one_ne_top hd ha
  simpa [Measure.dirac_apply' _ ha,hw] using he

theorem dirac_center {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {w : E} (h : w ∈ (Measure.dirac (0:E)).support) : w = 0 := by
  by_contra hn
  have hp := (Measure.mem_support_iff_forall _).mp h {(0:E)}ᶜ
    (isClosed_singleton.isOpen_compl.mem_nhds hn)
  simp at hp

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {F : E → X → ℝ}
    {μ : Measure E} [IsGaussian μ] {w : E}

/-- The Hellinger distance between the normalized densities `exp (F w)` and `exp (F y)`. -/
def fieldHellinger (ν : Measure X) (F : E → X → ℝ) (w y : E) :=
  √(hellingerSq (exponentialLaw ν (F w)) (exponentialLaw ν (F y))).toReal

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem LogField.measurable_distance (h : LogField ν F) (w : E) :
    Measurable (fieldHellinger ν F w) := by
  have := h.isProbabilityMeasure_exponentialLaw w
  exact measurable_exponential_hellinger (withDensity_absolutelyContinuous _ _) h.1 h.2.1

theorem LogField.lintegral_sampleLaw_le_quadraticError (h : LogField ν F)
    {n : ℕ} {K : Kernel E (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) E} [IsMarkovKernel R]
    (hR : IsPosterior μ K R) (hK : ∀ y, K y = sampleLaw (exponentialLaw ν (F y)) n)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hn : 0 < n*r^2) (hφ : gaussianConcentration μ w r ≤ n*r^2) :
    (∫⁻ x, R x {y | 135*r < fieldHellinger ν F w y} ∂sampleLaw (exponentialLaw ν (F w)) n)
      ≤ quadraticError (n*(25*r^2)) := by
  have hp : ∀ y, IsProbabilityMeasure (exponentialLaw ν (F y)) :=
      h.isProbabilityMeasure_exponentialLaw
  have ha (y) : exponentialLaw ν (F y) ≪ ν := withDensity_absolutelyContinuous _ _
  refine hR.gaussian_iid_far_le (q := fun y => exponentialLaw ν (F y)) hK (ha w) ha
    hc hw hr (by positivity) (by linarith) (by linarith)
    (h.inKLRegion_exponentialLaw w hr) ?_
      (measurableSet_lt measurable_const (h.measurable_distance w)) ?_
  · intro y z hy
    have hs := pow_le_pow_left₀ dist_nonneg hy 2
    exact (h.geometry y z).1.trans (by nlinarith)
  intro y hy
  change 135*r < fieldHellinger ν F w y at hy
  have hs := pow_lt_pow_left₀ hy (by positivity) (by decide : 2 ≠ 0)
  rw [fieldHellinger,sq_sqrt ENNReal.toReal_nonneg] at hs
  nlinarith

theorem LogField.gaussian_contraction (h : LogField ν F)
    {K : ∀ n : ℕ, Kernel E (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) E} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior μ (K n) (R n))
    (hK : ∀ n y, K n y = sampleLaw (exponentialLaw ν (F y)) n)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hφ : ∀ᶠ n in atTop, gaussianConcentration μ w (r n) ≤ n*(r n)^2) :
    Rejects atTop (fun n => sampleLaw (exponentialLaw ν (F w)) n) R
      (fun n => {y | 135*r n < fieldHellinger ν F w y}) := by
  refine rejects_of_mean (fun _ => measurableSet_lt measurable_const (h.measurable_distance w)) ?_
  by_cases hz : μ = Measure.dirac 0
  · have hw' := dirac_center (show w ∈ (Measure.dirac (0:E)).support by rwa [← hz])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr] with n hn
    rw [← hK,hw']
    have hR' : IsPosterior (Measure.dirac (0:E)) (K n) (R n) := by
      subst μ
      exact hR n
    exact (hR'.dirac_risk_eq_zero (measurableSet_lt measurable_const (h.measurable_distance 0))
      (by simp [fieldHellinger,hn.le])).symm
  have ht := tendsto_gaussian_information hc hz hw hr hφ
  have hu : Tendsto (fun n => n*(25*(r n)^2)) atTop atTop := by
    apply (ht.const_mul_atTop (by norm_num : (0:ℝ) < 25)).congr
    intro n
    ring
  refine tendsto_quadratic hu ?_
  filter_upwards [hr,hφ,ht.eventually (eventually_gt_atTop 0)] with n hn hφ' ht'
  exact h.lintegral_sampleLaw_le_quadraticError (hR n) (hK n) hc hw hn ht' hφ'

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.AnchoredField

/-! # Small uniform density balls inside anchored Gaussian balls
GV (2017), Theorem 11.21, pp. 321–322, and Lemma 2.5(iv), p. 17.
Use a neighborhood depending on the true density floor.
Subtract the entire anchored truth, including its constant term.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Metric Set
open scoped ENNReal
namespace NonparametricBayes

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace X]
    {ν : Measure X} {F : E → X → ℝ} {w : E} {a : X} {T : E →L[ℝ] V}

def fieldDensity (ν : Measure X) (F : E → X → ℝ) (w : E) (x : X) :=
  exp (F w x - logPartition ν (F w))

def densityNeighborhood (ν : Measure X) (F : E → X → ℝ) (w : E) (d : ℝ) :=
  {y | ∀ x, |fieldDensity ν F y x - fieldDensity ν F w x| ≤ d}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem exists_two_mul_le_fieldDensity (ν : Measure X) {B : ℝ} (h : ∀ x, -B ≤ F w x) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, 2*k ≤ fieldDensity ν F w x := by
  refine ⟨exp (-B-logPartition ν (F w))/2,by positivity,fun x => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact exp_le_exp.mpr (sub_le_sub (h x) le_rfl)

theorem IsAnchor.density_subset (ha : IsAnchor F a T)
    {k δ : ℝ} (hk : 0 < k) (hp : ∀ x, 2*k ≤ fieldDensity ν F w x)
    (hd : 0 < δ) (hu : δ ≤ 1) :
    densityNeighborhood ν F w (k/4*δ) ⊆ T ⁻¹' ball (T w) δ := by
  intro y hy
  change ∀ x, |fieldDensity ν F y x - fieldDensity ν F w x| ≤ k/4*δ at hy
  apply mem_ball.mpr
  refine lt_of_le_of_lt ((ha y w (δ/2)).mpr ?_) (half_lt_self hd)
  intro x
  have hm : ∀ z ∈ ({x,a} : Set X), k ≤ fieldDensity ν F y z ∧
      k ≤ fieldDensity ν F w z ∧ |fieldDensity ν F y z-fieldDensity ν F w z| ≤ k/4*δ := by
    intro z _
    have he := (abs_le.mp (hy z)).1
    exact ⟨by nlinarith [hp z],by linarith [hp z],hy z⟩
  have he := exponential_link_inverse_le (f := F y) (g := F w)
    (a := logPartition ν (F y)) (b := logPartition ν (F w)) hk hm
  exact he.trans_eq (by field_simp;ring)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    {μ : Measure E} [IsGaussian μ]

theorem gaussian_map_center (hc : (∫ y, y ∂μ) = 0) (T : E →L[ℝ] V) :
    (∫ v, v ∂μ.map T) = 0 := by
  rw [integral_map T.measurable.aemeasurable (by fun_prop)]
  exact (T.integral_comp_id_comm IsGaussian.integrable_id).trans (by rw [hc,map_zero])

omit [SecondCountableTopology E] [CompleteSpace E] [SecondCountableTopology V]
    [CompleteSpace V] [IsGaussian μ] in
theorem continuous_image_support (hw : w ∈ μ.support) (T : E →L[ℝ] V) :
    T w ∈ (μ.map T).support := by
  rw [Measure.mem_support_iff_forall] at hw ⊢
  intro S hs
  exact (hw _ (T.continuous.continuousAt.preimage_mem_nhds hs)).trans_le
    (Measure.le_map_apply T.measurable.aemeasurable S)

theorem anchor_prior_mass_le (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    (T : E →L[ℝ] V) {δ t : ℝ} (hd : 0 < δ)
    (h : t ≤ gaussianConcentration (μ.map T) (T w) δ) :
    μ (T ⁻¹' ball (T w) δ) ≤ ENNReal.ofReal (exp (-t)) := by
  rw [← Measure.map_apply T.measurable measurableSet_ball]
  exact gaussian_ball_le (gaussian_map_center hc T) (continuous_image_support hw T) hd h

end NonparametricBayes

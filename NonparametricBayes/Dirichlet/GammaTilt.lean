/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaSum
public import NonparametricBayes.Dirichlet.TiltIndependence
public import NonparametricBayes.Contraction.Product
public import Mathlib.Probability.Moments.Tilted

/-!
# Exponential tilting acts by a common rescaling of gamma variables
An auxiliary proof for independence of total and proportions, GV (2017),
Proposition G.2, p. 563. Cells with zero shape are included.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

theorem gammaCell_integrable_exp (a : ℝ≥0) {t : ℝ} (ht : t < 1) :
    Integrable (fun x => Real.exp (t*x)) (gammaCell a) := by
  by_contra h
  have hz : mgf id (gammaCell a) t = 0 := mgf_undef h
  rw [mgf_gammaCell_eq a ht] at hz
  exact (inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)).ne' hz

/-- Scalar tilt, including the zero shape. -/
theorem tilted_gammaCell_eq_map (a : ℝ≥0) {t : ℝ} (ht : t < 1) :
    (gammaCell a).tilted (fun x => t*x) = (gammaCell a).map (fun x => (1-t)⁻¹ * x) := by
  have hpos : 0 < 1-t := sub_pos.mpr ht
  have hprob : IsProbabilityMeasure ((gammaCell a).tilted (fun x => t*x)) :=
    isProbabilityMeasure_tilted (gammaCell_integrable_exp a ht)
  rw [← Measure.map_id (μ := (gammaCell a).tilted (fun x => t*x))]
  apply law_eq_of_mgf_near_zero measurable_id.aemeasurable (by fun_prop)
  filter_upwards [gt_mem_nhds hpos] with s hs
  have hst : t+s < 1 := by linarith
  have hr : (1-t)⁻¹*s < 1 := by rw [← div_eq_inv_mul, div_lt_iff₀ hpos]; linarith
  have he : mgf id ((gammaCell a).tilted (fun x => t*x)) s =
      mgf id (gammaCell a) (t+s) / mgf id (gammaCell a) t := by
    change (∫ y, Real.exp (s*y) ∂(gammaCell a).tilted (fun x => t*id x)) = _
    rw [integral_tilted_mul_eq_mgf, mgf, mgf, ← integral_div]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [id_eq, smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add, add_mul]
  rw [he, mgf_gammaCell_eq a hst, mgf_gammaCell_eq a ht]
  constructor
  · have hscale : mgf (fun x : ℝ => (1-t)⁻¹ * x) (gammaCell a) s =
        mgf id (gammaCell a) ((1-t)⁻¹*s) := mgf_const_mul _
    rw [hscale, mgf_gammaCell_eq _ hr, show 1 - (1-t)⁻¹ * s = (1-(t+s))/(1-t) by
      field_simp [hpos.ne']; ring, Real.div_rpow (sub_pos.mpr hst).le hpos.le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact div_ne_zero (inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)).ne'
      (inv_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne'

variable {I : Type*} [Fintype I]

/-- Under a tilt by the total, the normalized vector of weights does not change. -/
theorem gammaProportions_tilt_eq (a : I → ℝ≥0) {t : ℝ} (ht : t < 1) :
    ((Measure.pi fun i => gammaCell (a i)).tilted (fun x => t * ∑ i, x i)).map proportions =
      dirichletLaw a := by
  let P := fun i => gammaCell (a i)
  let f := fun i (x : ℝ) => ENNReal.ofReal (Real.exp (t*x) / mgf id (P i) t)
  let g := fun x : ℝ => (1-t)⁻¹ * x
  have hg : Measurable g := measurable_const.mul measurable_id
  have hp (i) : IsProbabilityMeasure ((P i).map g) := ⟨by
    rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have he : (Measure.pi P).tilted (fun x => t * ∑ i, x i) =
      (Measure.pi P).withDensity (fun x => ∏ i, f i (x i)) := by
    have hs : mgf (fun x => ∑ i, x i) (Measure.pi P) t = ∏ i, mgf id (P i) t := by
      rw [← mgf_id_map (by fun_prop : AEMeasurable (fun x : I → ℝ => ∑ i, x i) (Measure.pi P))]
      unfold P
      rw [map_sum_eq_gammaCell, mgf_gammaCell_eq _ ht, NNReal.coe_sum,
        Real.rpow_sum_of_pos (sub_pos.mpr ht), ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => (mgf_gammaCell_eq (a i) ht).symm
    apply withDensity_congr_ae
    refine .of_forall fun x => ?_
    change ENNReal.ofReal (Real.exp (t*∑ i, x i) /
      mgf (fun y => ∑ i, y i) (Measure.pi P) t) = _
    rw [hs, Finset.mul_sum, Real.exp_sum, ← Finset.prod_div_distrib]
    apply ENNReal.ofReal_prod_of_nonneg
    exact fun i _ => div_nonneg (Real.exp_pos _).le (mgf_pos (X := id)
      (gammaCell_integrable_exp (a i) ht)).le
  have hprod : (Measure.pi P).withDensity (fun x => ∏ i, f i (x i)) =
      Measure.pi (fun i => (P i).map g) :=
    pi_withDensity_eq_withDensity_prod (fun i => by unfold f; fun_prop)
      (fun i => tilted_gammaCell_eq_map (a i) ht)
  change ((Measure.pi P).tilted _).map _ = _
  rw [he, hprod, ← Measure.pi_map_pi (μ := P) (f := fun _ => g) (fun _ => hg.aemeasurable),
    Measure.map_map measurable_proportions (by unfold g; fun_prop)]
  unfold dirichletLaw
  congr 1
  funext x i
  simp only [Function.comp_apply, proportions, g, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero (sub_pos.mpr ht).ne')

/-- Independence of the proportions and total, GV G.2, p. 563, including
deterministic zero coordinates. -/
theorem indepFun_proportions (a : I → ℝ≥0) :
    IndepFun proportions (fun x => ∑ i, x i) (Measure.pi fun i => gammaCell (a i)) := by
  apply indepFun_indep_of_tilt_invariant measurable_proportions (by fun_prop)
  filter_upwards [gt_mem_nhds zero_lt_one] with t ht
  refine ⟨?_, gammaProportions_tilt_eq a ht⟩
  rw [← mgf_id_map (by fun_prop :
    AEMeasurable (fun x : I → ℝ => ∑ i, x i) (Measure.pi fun i => gammaCell (a i))),
    map_sum_eq_gammaCell, mgf_gammaCell_eq _ ht]
  exact inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)

end NonparametricBayes

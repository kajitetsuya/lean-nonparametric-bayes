/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaTilt
public import NonparametricBayes.Dirichlet.GammaShift
public import NonparametricBayes.Dirichlet.Aggregation

/-! # Dirichlet weighting identities
GV (2017), Propositions G.2, G.3, and G.8, pp. 563 and 566.
The test function can be unbounded. All integrals here are nonnegative.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I]

/-- Integrating a function of the proportions times the total can be done
using the Dirichlet law and the sum of shapes. -/
theorem gamma_total_integral (a : I → ℝ≥0) {h : (I → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ x, h (proportions x) * ENNReal.ofReal (∑ i, x i) ∂(Measure.pi fun i => gammaCell (a i))) =
      (∫⁻ p, h p ∂dirichletLaw a) * ((∑ i, a i : ℝ≥0) : ℝ≥0∞) := by
  let P := Measure.pi fun i => gammaCell (a i)
  let s := fun x : I → ℝ => ∑ i, x i
  have hs : Measurable s := by unfold s; fun_prop
  have hi := (indepFun_proportions a).comp hh (measurable_id.ennreal_ofReal)
  have he : (∫⁻ x, ENNReal.ofReal (s x) ∂P) = ((∑ i, a i : ℝ≥0) : ℝ≥0∞) := by
    rw [← lintegral_map (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) hs]
    unfold P s
    rw [map_sum_eq_gammaCell]
    exact lintegral_gammaCell_eq _
  rw [dirichletLaw, lintegral_map hh measurable_proportions, ← he]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hh.comp measurable_proportions) hs.ennreal_ofReal hi

/-- The weighted law after one observation. No restriction is imposed on
the shapes of the other categories. -/
theorem dirichlet_weighted_eq [DecidableEq I] (a : I → ℝ≥0) (j : I) (hj : 0 < a j)
    {h : (I → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ p, h p * ENNReal.ofReal (p j) ∂dirichletLaw a) * ((∑ i, a i : ℝ≥0) : ℝ≥0∞) =
      (∫⁻ p, h p ∂dirichletLaw (Function.update a j (a j+1))) * (a j : ℝ≥0∞) := by
  let P := Measure.pi fun i => gammaCell (a i)
  have hp : 0 < (a j:ℝ) := by exact_mod_cast hj
  have hf : Measurable (fun p => h p * ENNReal.ofReal (p j)) := hh.mul (measurable_pi_apply j).ennreal_ofReal
  rw [← gamma_total_integral a hf]
  conv_rhs =>
    rw [dirichletLaw, lintegral_map hh measurable_proportions,
        ← withDensity_pi_gammaCell_eq_pi_gammaCell a j hj,
      lintegral_withDensity_eq_lintegral_mul _ (g := fun x => h (proportions x))
        (show Measurable (fun x : I → ℝ => ENNReal.ofReal (x j / a j)) by fun_prop) (hh.comp measurable_proportions),
      ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  have hall : ∀ᵐ x ∂P, ∀ i, 0 ≤ x i ∧ (0 < x i ↔ 0 < a i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun k => gammaCell (a k)) i).ae (gammaCell_support _)
  apply lintegral_congr_ae
  filter_upwards [hall] with x hx
  have ht : 0 < ∑ i, x i := lt_of_lt_of_le ((hx j).2.mpr hj)
    (Finset.single_le_sum (f := x) (fun i _ => (hx i).1) (Finset.mem_univ j))
  simp only [proportions, Pi.mul_apply]
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_coe_nnreal,
    mul_assoc, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    mul_comm (_ / (a j : ℝ≥0∞)), mul_assoc,
    ENNReal.div_mul_cancel (by exact_mod_cast hj.ne') ENNReal.coe_ne_top]

/-- First moment, in a form that also includes shapes equal to zero. -/
theorem dirichlet_mean_mul_eq (a : I → ℝ≥0) (j : I) :
    (∫⁻ p, ENNReal.ofReal (p j) ∂dirichletLaw a) * ((∑ i, a i : ℝ≥0) : ℝ≥0∞) = a j := by
  classical
  by_cases hj : a j = 0
  · have h : ∀ᵐ x ∂(Measure.pi fun i => gammaCell (a i)), x j = 0 := by
      have he : ∀ᵐ t ∂gammaCell (a j), t = 0 := by simp [hj, gammaCell]
      exact (Measure.quasiMeasurePreserving_eval (fun k => gammaCell (a k)) j).ae he
    rw [dirichletLaw, lintegral_map (measurable_pi_apply j).ennreal_ofReal measurable_proportions]
    have hz : (∫⁻ x, ENNReal.ofReal (proportions x j) ∂(Measure.pi fun i => gammaCell (a i))) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [h] with x hx
      simp [proportions,hx]
    rw [hz, zero_mul, hj, ENNReal.coe_zero]
  simpa using dirichlet_weighted_eq a j (pos_iff_ne_zero.mpr hj)
    (h := fun _ => 1) measurable_const

end NonparametricBayes

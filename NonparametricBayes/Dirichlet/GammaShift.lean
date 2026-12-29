/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.Dirichlet
public import NonparametricBayes.Contraction.Product

/-! # Size bias of unit-rate gamma weights
An ingredient for GV (2017), Proposition G.8, p. 566. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- Biasing a positive-shape cell by its weight divided by its shape increments
the shape by one. No density ratio at the origin has to be specified. -/
theorem withDensity_gammaCell_eq_gammaCell {a : ℝ≥0} (ha : 0 < a) :
    (gammaCell a).withDensity (fun x => ENNReal.ofReal (x / a)) = gammaCell (a+1) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  rw [gammaCell, ite_eq_right ha.ne', gammaCell, ite_eq_right (by positivity : a+1 ≠ 0),
    gammaMeasure, gammaMeasure, ← withDensity_mul _
      (show Measurable (gammaPDF a 1) from (measurable_gammaPDFReal _ _).ennreal_ofReal) (by fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  rw [Pi.mul_apply]
  rcases hx.lt_or_gt with h | h
  · simp [gammaPDF_of_neg h]
  rw [gammaPDF_of_nonneg h.le, gammaPDF_of_nonneg h.le,
    ← ENNReal.ofReal_mul' (div_nonneg h.le hp.le)]
  congr 1
  rw [NNReal.coe_add, NNReal.coe_one, add_sub_cancel_right,
    Real.Gamma_add_one hp.ne', Real.one_rpow, Real.one_rpow,
    Real.rpow_sub_one h.ne']
  field_simp

/-- Expectation of a gamma cell as a nonnegative integral, including zero shape. -/
theorem lintegral_gammaCell_eq (a : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal x ∂gammaCell a) = a := by
  by_cases ha : a = 0
  · simp [gammaCell, ha]
  have hp : 0 < (a:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
  have he :=
      congrArg (fun m : Measure ℝ => m univ)
        (withDensity_gammaCell_eq_gammaCell (a := a) (by exact_mod_cast hp))
  change (gammaCell a).withDensity (fun x => ENNReal.ofReal (x / a)) univ = _ at he
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] at he
  simp_rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_coe_nnreal, div_eq_mul_inv] at he
  rw [lintegral_mul_const _ (by fun_prop)] at he
  have hz : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  have he' := congrArg (fun y : ℝ≥0∞ => y * a) he
  rw [mul_assoc, ENNReal.inv_mul_cancel hz ENNReal.coe_ne_top, mul_one, one_mul] at he'
  exact he'

/-- Increment one coordinate by size bias in a heterogeneous product. -/
theorem withDensity_pi_gammaCell_eq_pi_gammaCell {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ≥0) (j : I) (hj : 0 < a j) :
    (Measure.pi fun i => gammaCell (a i)).withDensity
      (fun x => ENNReal.ofReal (x j / a j)) =
    Measure.pi (fun i => gammaCell (Function.update a j (a j+1) i)) := by
  let f := fun i : I => if i = j then (fun x : ℝ => ENNReal.ofReal (x / a j)) else (1 : ℝ → ℝ≥0∞)
  have hf (i : I) : Measurable (f i) := by unfold f; split <;> fun_prop
  have h (i : I) : (gammaCell (a i)).withDensity (f i) =
      gammaCell (Function.update a j (a j+1) i) := by
    by_cases hi : i = j
    · subst i; simpa [f] using withDensity_gammaCell_eq_gammaCell hj
    simp [f, hi]
  have he : (fun x : I → ℝ => ENNReal.ofReal (x j / a j)) = fun x => ∏ i, f i (x i) := by
    funext x
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (by
      intro i _ hi; simp [f,hi])]
    simp [f]
  rw [he]
  exact pi_withDensity_eq_withDensity_prod hf h

end NonparametricBayes

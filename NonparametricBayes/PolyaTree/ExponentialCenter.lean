/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaShift
public import NonparametricBayes.Dirichlet.GammaTilt
public import Mathlib.Probability.Moments.MGFAnalytic

/-! # First two moments of the unit gamma cell
Castillo (2017), Theorem 3, pp. 2080–2081. The second moment
is obtained by size biasing the exponential variable once.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

theorem integral_gammaCell_eq (a : ℝ≥0) : (∫ x, x ∂gammaCell a) = a := by
  rw [integral_eq_lintegral_of_nonneg_ae ((gammaCell_support a).mono fun _ hx => hx.1)
    measurable_id'.aestronglyMeasurable,lintegral_gammaCell_eq,ENNReal.coe_toReal]

theorem gammaCell_pow_integrable (a : ℝ≥0) (k : ℕ) :
    Integrable (fun x => x^k) (gammaCell a) := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [gt_mem_nhds zero_lt_one] with t ht
  exact gammaCell_integrable_exp _ ht

theorem integral_gammaCell_eq_two : (∫ x, x^2 ∂gammaCell 1) = 2 := by
  have hh := withDensity_gammaCell_eq_gammaCell (a := 1) zero_lt_one
  simp only [NNReal.coe_one,div_one] at hh
  have he := integral_withDensity_eq_integral_toReal_smul (μ := gammaCell 1)
    (f := fun x => ENNReal.ofReal x) (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x => x)
  rw [hh,integral_gammaCell_eq] at he
  have ht : ((1+1:ℝ≥0):ℝ) = 2 := by norm_num
  refine Eq.trans ?_ (he.symm.trans ht)
  refine integral_congr_ae ?_
  filter_upwards [gammaCell_support 1] with x hx
  rw [ENNReal.toReal_ofReal hx.1,smul_eq_mul,pow_two]

theorem exponential_centered :
    (∫ x, x-1 ∂gammaCell 1) = 0 ∧ (∫ x, (x-1)^2 ∂gammaCell 1) = 1 := by
  have hi : Integrable (fun x => x) (gammaCell 1) := by
    simpa only [pow_one] using gammaCell_pow_integrable 1 1
  constructor
  · rw [integral_sub hi (integrable_const _),integral_gammaCell_eq,integral_const,
      probReal_univ,one_smul,NNReal.coe_one,sub_self]
  have he (x : ℝ) : (x-1)^2 = x^2-2*x+1 := by ring
  have hj := gammaCell_pow_integrable 1 2
  have hk := hi.const_mul 2
  simp_rw [he]
  rw [integral_add (show Integrable (fun x => x^2-2*x) (gammaCell 1) from hj.sub hk)
    (integrable_const _),integral_sub hj hk,integral_gammaCell_eq_two,integral_const_mul,
    integral_gammaCell_eq,integral_const,probReal_univ,one_smul,NNReal.coe_one]
  norm_num

end NonparametricBayes

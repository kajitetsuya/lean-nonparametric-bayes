/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ReciprocalWeights
public import NonparametricBayes.GaussianProcess.CellKernel
public import NonparametricBayes.GaussianProcess.GaussianProjection

/-! # Marginal exponential moments with unbounded conditional variance
Rosa, arXiv:2512.20503v1, Assumption 4, PDF pp. 5–6. The conditional variance grows like
the negative log of a cell probability. The unconditional law has
an exponential moment because the cells become rare.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis
attribute [local instance] isProbabilityMeasure_design

theorem measure_design_eq_one : design (⋃ j, cell j) = 1 := by
  rw [measure_iUnion (fun _ _ h => cell_disjoint h) (fun _ => measurableSet_Ioc)]
  have he (i : ℕ) : design (cell i) = ENNReal.ofReal (mass i) := by
    rw [mass,← measureReal_design_eq,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (mass_pos i).le) hasSum_mass.summable,
    hasSum_mass.tsum_eq,ENNReal.ofReal_one]

theorem lintegral_design_eq (r : ℕ → ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f (reading r x) ∂design) = ∑' j, ENNReal.ofReal (mass j) * f (r j) := by
  have he : design.restrict (⋃ j, cell j) = design := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change design (⋃ j, cell j)ᶜ = 0
    rw [measure_compl (MeasurableSet.iUnion (fun j => show MeasurableSet (cell j) from measurableSet_Ioc)) (measure_ne_top _ _),
      measure_univ,measure_design_eq_one,tsub_self]
  conv_lhs => rw [← he]
  rw [lintegral_iUnion (fun j => show MeasurableSet (cell j) from measurableSet_Ioc) (fun _ _ h => cell_disjoint h)]
  refine tsum_congr fun j => ?_
  rw [setLIntegral_congr_fun (show MeasurableSet (cell j) from measurableSet_Ioc)
    (g := fun _ => f (r j)) (fun _ hx => by rw [reading_eq hx]),
    setLIntegral_const,mul_comm,mass,← measureReal_design_eq,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

def exactPosterior (r : ℕ → ℝ) :=
  normalKernel (f := fun _ : ℝ => 0) (v := fun x => (reading r x).toNNReal)
    measurable_const (reading_measurable r).real_toNNReal

theorem isMarkovKernel_exactPosterior (r : ℕ → ℝ) : IsMarkovKernel (exactPosterior r) := by
  unfold exactPosterior;infer_instance

attribute [local instance] isMarkovKernel_exactPosterior

theorem lintegral_compProd_design_eq (a : ℝ) (ha : a^2 = 1/4) :
    (∫⁻ z, ENNReal.ofReal (exp (a*z.2)) ∂(design ⊗ₘ exactPosterior inflation)) =
      ENNReal.ofReal (∑' j, expBudget j) := by
  rw [Measure.lintegral_compProd (by fun_prop)]
  let f := fun u : ℝ => ENNReal.ofReal (exp ((u.toNNReal:ℝ)/8))
  refine (lintegral_congr (g := fun x => f (reading inflation x)) ?_).trans ?_
  · intro x
    change (∫⁻ y, ENNReal.ofReal (exp (a*y)) ∂gaussianReal 0 (reading inflation x).toNNReal) = _
    rw [normal_mgf_lintegral,ha]
    unfold f
    congr 2
    ring
  rw [lintegral_design_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun j => show 0 ≤ expBudget j from mul_nonneg (mass_pos j).le (exp_pos _).le) expBudget_summable]
  refine tsum_congr fun j => ?_
  rw [expBudget,ENNReal.ofReal_mul (mass_pos _).le]
  unfold f
  rw [Real.coe_toNNReal _ (inflation_pos j).le]

end NonparametricBayes.RidgeRegression

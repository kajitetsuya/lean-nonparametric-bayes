/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ClippedExcess
public import NonparametricBayes.PolyaTree.PathConvergence

/-! # Target log loss of refining path histograms
GV (2017), (7.1) and Theorem 7.1, pp. 165–166.
The inverse cell density has expectation at most one under
the target distribution, including targets with empty cells.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {P μ : Measure (ℕ → A)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem inverse_projection_le (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    {c : ℝ≥0∞} (hc : c ≠ ∞) {n : ℕ} (h : ∀ x, c * μ (pathCell x n) = 1) :
    (∫⁻ x, (c * P (pathCell x n))⁻¹ ∂P) ≤ 1 := by
  let d := fun x => c * P (pathCell x n)
  have hd : Measurable[pathFiltration A n] d := measurable_const.mul (cell_mass_measurable P n)
  have hl := (pathFiltration A).le n
  have hm := hd.mono hl le_rfl
  have he : P.trim hl = (μ.withDensity d).trim hl := by
    refine @Measure.ext _ (pathFiltration A n) _ _ fun s hs => ?_
    obtain ⟨hs',hu⟩ := (show MeasurableSet[pathSigma A n] s from hs)
    rw [trim_measurableSet_eq hl hs,trim_measurableSet_eq hl hs,withDensity_apply _ hs']
    exact (pathCell_projection_eq _ _ hc h hs' hu).symm
  rw [← lintegral_trim hl (f := fun x => (d x)⁻¹) hd.inv,he,
    lintegral_trim hl (f := fun x => (d x)⁻¹) hd.inv,lintegral_withDensity_eq_lintegral_mul _ hm (g := fun x => (d x)⁻¹) hm.inv]
  exact (lintegral_mono (g := fun _ => 1) (fun _ => ENNReal.mul_inv_le_one _)).trans (by simp)

theorem path_projection_excess (ha : FiniteKL P μ) {c : ℕ → ℝ≥0∞}
    (hc : ∀ n, c n ≠ ∞) (h : ∀ n x, c n * μ (pathCell x n) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      Integrable (fun x => extraLogLoss (P.rnDeriv μ x) (c n * P (pathCell x n))) P ∧
      (∫ x, extraLogLoss (P.rnDeriv μ x) (c n * P (pathCell x n)) ∂P) < ε := by
  have hd := absolutelyContinuous_finiteKL ha
  have hp : ∀ᵐ x ∂P, P.rnDeriv μ x ∈ Ioo (0:ℝ≥0∞) ∞ := by
    filter_upwards [Measure.rnDeriv_pos hd,hd.ae_le (Measure.rnDeriv_lt_top P μ)]
      with x hx hy using ⟨hx,hy⟩
  have hm (n : ℕ) : Measurable (fun x => c n * P (pathCell x n)) :=
    measurable_const.mul ((cell_mass_measurable P n).mono ((pathFiltration A).le n) le_rfl)
  exact extraLogLoss_eventually (Measure.measurable_rnDeriv _ _) hm hp
    (fun n => ae_of_all _ fun x => (ENNReal.mul_ne_top (hc n) (measure_ne_top _ _)).lt_top)
    (finiteKL_integrable_llr ha) (fun n => inverse_projection_le P (hc n) (h n))
    (hd.ae_le (tendsto_path_density hd hc h)) hε

end NonparametricBayes

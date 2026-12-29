/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DesignImage

/-! # The two fixed-multiplier assertions in Gaussian regression
GV (2017), Theorem 11.23, p. 323. The rate equation alone
permits bounded N ε². Neither conclusion with fixed constants
is valid in this generality. This does not contradict the
moving-multiplier Definitions 8.1 and 8.34, pp. 192 and 218.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Metric Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

attribute [local instance] isMarkovKernel_singleExperiment isProbabilityMeasure_designPrior

/-- The empirical norm of the path in the one-coordinate design. -/
def empiricalSignal (n : ℕ) (z : ℝ) :=
  √((∑ i ∈ Finset.range (n+1), (signalDesign z i)^2) / ((n:ℝ)+1))

variable {R : ∀ n : ℕ, Kernel (ℝ × (Fin n → ℝ)) (ℝ × ℝ)}
    [∀ n, IsMarkovKernel (R n)]

theorem design_fixed_upper (hR : ∀ n, IsPosterior designPrior (singleExperiment n) (R n))
    (D M : ℝ) :
    ¬ Rejects atTop designTruth R (fun n =>
      {θ | M * designRadius D n < empiricalSignal n θ.1 + |θ.2-3/2|}) := by
  refine not_rejects_design_rejected (x := M*D+2) hR zero_lt_one (.of_forall fun n => ?_)
  rintro ⟨z,s⟩ ⟨hz,_⟩
  have he := mem_ball.mp hz
  rw [Real.dist_eq,abs_lt] at he
  have hh : M*D < |z| := (show M*D < z by linarith [he.1]).trans_le (le_abs_self z)
  change M * designRadius D n < empiricalSignal n z + |s-3/2|
  rw [empiricalSignal,signalDesign_empirical_eq,designRadius,← mul_div_assoc]
  exact lt_add_of_lt_of_nonneg ((div_lt_div_iff_of_pos_right (by positivity)).mpr hh)
    (abs_nonneg _)

theorem design_fixed_lower (hR : ∀ n, IsPosterior designPrior (singleExperiment n) (R n))
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    ¬ Rejects atTop designTruth R (fun n => {θ | empiricalSignal n θ.1 ≤ m*designRadius d n}) := by
  refine not_rejects_design_rejected (x := 0) hR (mul_pos hm hd) (.of_forall fun n => ?_)
  rintro ⟨z,s⟩ ⟨hz,_⟩
  have he : |z| < m*d := by simpa only [Real.dist_eq,sub_zero] using mem_ball.mp hz
  change empiricalSignal n z ≤ _
  rw [empiricalSignal,signalDesign_empirical_eq,designRadius,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he.le (sqrt_nonneg _)

theorem gaussianProcess_regression_counterexample (hR : ∀ n, IsPosterior designPrior (singleExperiment n) (R n)) :
    ∃ D : ℝ, 1 ≤ D ∧ Tendsto (designRadius D) atTop (𝓝 0) ∧
      (∀ n : ℕ, ((n:ℝ)+1)*(designRadius D n)^2 = D^2 ∧
        gaussianConcentration (designImage n) 0 (designRadius D n) ≤
          ((n:ℝ)+1)*(designRadius D n)^2) ∧
      (∀ M : ℝ, ¬ Rejects atTop designTruth R (fun n =>
        {θ | M*designRadius D n < empiricalSignal n θ.1 + |θ.2-3/2|})) ∧
      ∀ C : ℝ, ∃ d : ℝ, 0 < d ∧ Tendsto (designRadius d) atTop (𝓝 0) ∧
        (∀ n : ℕ, C*(((n:ℝ)+1)*(designRadius D n)^2) ≤
          gaussianConcentration (designImage n) 0 (designRadius d n)) ∧
        ∀ m : ℝ, 0 < m → ¬ Rejects atTop designTruth R
          (fun n => {θ | empiricalSignal n θ.1 ≤ m*designRadius d n}) := by
  obtain ⟨D,hD,h⟩ := exists_design_budget
  refine ⟨D,hD,tendsto_designRadius D,fun n => ⟨designRadius_information_eq D n,h n⟩,
    design_fixed_upper hR D,fun C => ?_⟩
  obtain ⟨d,hd,hu⟩ := exists_le_gaussianConcentration (C*D^2)
  refine ⟨d,hd,tendsto_designRadius d,?_,fun m hm => design_fixed_lower hR hd hm⟩
  intro n
  rw [designRadius_information_eq]
  exact hu n

end NonparametricBayes

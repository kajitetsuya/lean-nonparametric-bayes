/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TubeEntropy
public import NonparametricBayes.GaussianProcess.CovarianceSupport

/-! # Gaussian sieves with separate central mass and escape budgets
GV (2017), Theorem 11.20, pp. 319–320, (11.12)–(11.15).
For central cost t and escape exponent u take M² = 5(t+u).
This also applies below the threshold log 2 in the book.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {w : E} {r t u C : ℝ}

theorem exists_gaussian_sieve_of_center (hc : (∫ x, x ∂μ) = 0) (hr : 0 < r)
    (h : ENNReal.ofReal (exp (-t)) ≤ μ (ball 0 r)) (hu : 0 < t+u) :
    ∃ (S : Set E) (F : Finset E), IsOpen S ∧ (F : Set E) ⊆ S ∧
      StrictNet S dist (3*r) F ∧ (F.card:ℝ) ≤ exp ((7*t+5*u)/2) ∧
      μ Sᶜ ≤ ENNReal.ofReal (exp (-u)) := by
  let M := √(5*(t+u))
  have hp : 0 < M := sqrt_pos.mpr (by positivity)
  have he : M^2 = 5*(t+u) := sq_sqrt (by positivity)
  obtain ⟨F,_,hf,hn,hb⟩ := exists_coe_le_shiftBody hc hr h hr M
  refine ⟨covarianceTube μ M r,F,isOpen_covarianceTube _ _ _,hf,?_,?_,?_⟩
  · rwa [show 3*r = 2*r+r by ring]
  · exact hb.trans_eq (congrArg exp (by rw [he];ring))
  exact (measure_compl_covarianceTube_le hc hp hr h).trans_eq
    (congrArg ENNReal.ofReal (congrArg exp (by rw [he];ring)))

theorem gaussian_concentration_mass (hc : (∫ x, x ∂μ) = 0)
    (hw : w ∈ μ.support) (hr : 0 < r) (h : gaussianConcentration μ w r ≤ t) :
    ENNReal.ofReal (exp (-t)) ≤ μ (ball 0 r) ∧
    ENNReal.ofReal (exp (-t)) ≤ μ (ball w (2*r)) := by
  rw [gaussian_support hc] at hw
  have hp := (centeredBallMax_gaussian hc).positive hr
  have hf := measure_ne_top μ (ball 0 r)
  have ha : ENNReal.ofReal (exp (decentering μ w r - t)) ≤ μ (ball 0 r) := by
    have hh : decentering μ w r - t ≤ log (μ.real (ball 0 r)) :=
      sub_le_comm.mp h
    have he := exp_le_exp.mpr hh
    rw [measureReal_def,exp_log (ENNReal.toReal_pos hp.ne' hf)] at he
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (ENNReal.ofReal_toReal hf)
  constructor
  · exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (by linarith [decentering_nonneg hw hr]))) ha
  refine le_trans ?_ (le_shift hc hw hr)
  refine le_trans ?_ (mul_le_mul' le_rfl ha)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show
    -decentering μ w r + (decentering μ w r - t) = -t by ring]

/-- One-shot form of GV 11.20. Set t = n ε² and r = ε.
The comparison constant may equal one. -/
theorem gaussian_sieve (hc : (∫ x, x ∂μ) = 0) (hw : w ∈ μ.support)
    (hr : 0 < r) (ht : 0 < t) (hC : 1 ≤ C) (h : gaussianConcentration μ w r ≤ t) :
    ∃ (S : Set E) (F : Finset E), MeasurableSet S ∧ (F : Set E) ⊆ S ∧
      StrictNet S dist (3*r) F ∧ (F.card:ℝ) ≤ exp (6*C*t) ∧
      μ Sᶜ ≤ ENNReal.ofReal (exp (-(C*t))) ∧
      ENNReal.ofReal (exp (-t)) ≤ μ (ball w (2*r)) := by
  obtain ⟨ha,hb⟩ := gaussian_concentration_mass hc hw hr h
  have hCt := le_mul_of_one_le_left ht.le hC
  obtain ⟨S,F,hs,hf,hn,he,hu⟩ :=
    exists_gaussian_sieve_of_center hc hr ha (show 0 < t+C*t by linarith)
  exact ⟨S,F,hs.measurableSet,hf,hn,he.trans (exp_le_exp.mpr (by linarith)),hu,hb⟩

end NonparametricBayes

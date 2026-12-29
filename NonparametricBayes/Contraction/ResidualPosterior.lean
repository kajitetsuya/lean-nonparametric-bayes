/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ResidualLaw

/-! # Posterior odds on the low-likelihood atom
GV (2017), Theorem 8.20, p. 207. The model contains the truth.
Every posterior version agrees on the atom used below.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.ResidualExample

def tiny (t : ℝ≥0) := price (2*info t + t/2)

theorem tiny_pos (t : ℝ≥0) : 0 < tiny t := price_pos _

theorem tiny_le (t : ℝ≥0) : tiny t ≤ 1/2 :=
  price_le (by unfold info; positivity)

def prior (t : ℝ≥0) : Measure Bool := ENNReal.ofReal (tiny t) • Measure.dirac true +
  ENNReal.ofReal (1-tiny t) • Measure.dirac false

instance isProbabilityMeasure_prior (t : ℝ≥0) : IsProbabilityMeasure (prior t) := by
  have h := tiny_le t
  constructor
  simp only [prior,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (tiny_pos _).le (by linarith),add_sub_cancel,ENNReal.ofReal_one]

def experiment (t : ℝ≥0) : Kernel Bool (Fin 3) := Kernel.boolKernel (alternative t) trueLaw

instance isMarkovKernel_experiment (t : ℝ≥0) : IsMarkovKernel (experiment t) := by
  unfold experiment
  infer_instance

theorem prior_ratio_bound (t : ℝ≥0) :
    0 < prior t {false} ∧ prior t {true} ≤
      ENNReal.ofReal (Real.exp (-(2*info t))) * prior t {false} *
        ENNReal.ofReal (Real.exp (-(t:ℝ)/2)) := by
  have h := tiny_le t
  have hp : 0 < 1-tiny t := by linarith
  simp only [prior,add_apply,smul_apply,smul_eq_mul,Measure.dirac_apply,
    Set.indicator_apply,mem_singleton_iff,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,ite_true,Pi.one_apply,mul_zero,zero_add,add_zero,mul_one]
  refine ⟨ENNReal.ofReal_pos.mpr hp,?_⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  conv_lhs => unfold tiny price
  rw [show -(2*info t + t/2) = -(2*info t) + -(t:ℝ)/2 by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-tiny t by linarith)
    (show 0 ≤ Real.exp (-(2*info t)) * Real.exp (-(t:ℝ)/2) by positivity)]

theorem toReal_eq_tiny (t : ℝ≥0) {R : Kernel (Fin 3) Bool} [IsMarkovKernel R]
    (hr : IsPosterior (prior t) (experiment t) R) :
    (R 0 {true}).toReal =
      (tiny t*(1/2))/(tiny t*(1/2) + (1-tiny t)*price (info t+t)) := by
  have h := tiny_le t
  have hi := tiny_pos t
  have hc := price_pos (info t+t)
  have hq : 0 < 1-tiny t := by linarith
  have he : (∫⁻ θ, experiment t θ {0} ∂prior t) =
      ENNReal.ofReal (tiny t*(1/2) + (1-tiny t)*price (info t+t)) := by
    rw [prior,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
      lintegral_dirac,lintegral_dirac,smul_eq_mul,smul_eq_mul]
    change ENNReal.ofReal (tiny t) * trueLaw {0} + ENNReal.ofReal (1-tiny t) * alternative t {0} = _
    rw [trueLaw_zero,alternative_zero,← ENNReal.ofReal_mul hi.le,← ENNReal.ofReal_mul hq.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h0 := he.trans_ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hr.apply_atom_eq h0 (measurableSet_singleton true),he,Measure.restrict_singleton,
    lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  have hv : prior t {true} = ENNReal.ofReal (tiny t) := by simp [prior]
  rw [hv,show experiment t true {0} = _ from trueLaw_zero,← ENNReal.ofReal_mul hi.le,
    ENNReal.toReal_div,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]

end NonparametricBayes.ResidualExample

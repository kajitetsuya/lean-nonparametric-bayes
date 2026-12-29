/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DesignCount
public import NonparametricBayes.GaussianProcess.BasisExperiment
public import NonparametricBayes.GaussianProcess.ReciprocalPartition

/-! # A fixed polynomial spectrum and its middle frequency counts
Rosa, arXiv:2512.20503v1, Theorem 1. Number coordinates from zero. Use reciprocal
intervals and n=m⁴ observations. The design probabilities are
also the coordinate prior variances.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis EmpiricalGram
attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample

def mass (j : ℕ) := 1/scale j
def spectrum (j : ℕ) := mass j ^ 2
def block (m : ℕ) (i : Fin m) := m+i.val

theorem mass_pos (j : ℕ) : 0 < mass j := one_div_pos.mpr (scale_pos j)

theorem scale_bounds (j : ℕ) :
    (j+1:ℝ)^2 ≤ scale j ∧ scale j ≤ 2*(j+1:ℝ)^2 := by
  unfold scale
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem spectrum_bounds (j : ℕ) :
    1/(4*(j+1:ℝ)^4) ≤ spectrum j ∧ spectrum j ≤ 1/(j+1:ℝ)^4 := by
  have h := scale_bounds j
  rw [spectrum,mass,div_pow,one_pow]
  refine ⟨one_div_le_one_div_of_le (sq_pos_of_pos (scale_pos _)) ?_,
    one_div_le_one_div_of_le (by positivity) ?_⟩
  · exact (pow_le_pow_left₀ (scale_pos j).le h.2 2).trans_eq (by ring)
  exact le_trans (by apply le_of_eq;ring) (pow_le_pow_left₀ (sq_nonneg _) h.1 2)

theorem block_bounds {m : ℕ} (i : Fin m) :
    (m:ℝ)^2 ≤ scale (block m i) ∧ scale (block m i) ≤ 6*(m:ℝ)^2 := by
  have hu : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  have hp : 1 ≤ (m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  unfold scale block
  push_cast
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  refine le_trans (mul_le_mul (show (m:ℝ)+i.val+1 ≤ 2*m by linarith)
    (show (m:ℝ)+i.val+2 ≤ 3*m by linarith) (by positivity) (by positivity)) ?_
  linarith

def regular (m j : ℕ) (x : Draw (m^4)) :=
  (m:ℝ)^2/12 ≤ hits (cell j) x ∧ hits (cell j) x ≤ 2*(m:ℝ)^2

theorem measurableSet_setOf_regular (m j : ℕ) : MeasurableSet {x | regular m j x} := by
  have hf : Measurable (hits (n := m^4) (cell j)) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const.indicator (show MeasurableSet (cell j) from measurableSet_Ioc)).comp
        (measurable_pi_apply i)
  exact (measurableSet_le measurable_const hf).inter (measurableSet_le hf measurable_const)

theorem one_div_two_le_measureReal_sample {m : ℕ} (hm : 400 ≤ m) (i : Fin m) :
    1/2 ≤ (sample design (m^4)).real {x | regular m (block m i) x} := by
  let j := block m i
  let M := (m:ℝ)^4*mass j
  have hp : (400:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < m := by omega
  have hu := scale_pos j
  have ha := block_bounds i
  change (m:ℝ)^2 ≤ scale j ∧ scale j ≤ 6*(m:ℝ)^2 at ha
  have hl : (m:ℝ)^2/6 ≤ M := by
    unfold M mass
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hu]
    linarith [mul_le_mul_of_nonneg_left ha.2 (sq_nonneg (m:ℝ))]
  have hb : M ≤ (m:ℝ)^2 := by
    unfold M mass
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hu]
    linarith [mul_le_mul_of_nonneg_left ha.1 (sq_nonneg (m:ℝ))]
  have hc := measure_sample_le (P := design) (A := cell j) measurableSet_Ioc
    (show 0 < m^4 by positivity) (by rw [measureReal_design_eq];exact mass_pos j)
  rw [measureReal_design_eq,Nat.cast_pow] at hc
  have h : sample design (m^4) {x | regular m j x}ᶜ ≤ ENNReal.ofReal (exp (1-M/800)) := by
    refine (measure_mono ?_).trans hc
    intro x hx
    change M/2 < |hits (cell j) x-M|
    by_contra! he
    exact hx ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [← measureReal_def,probReal_compl_eq_one_sub (measurableSet_setOf_regular m j),
    ENNReal.toReal_ofReal (exp_pos _).le] at ht
  have hr : exp (1-M/800) ≤ (1:ℝ)/2 := by
    refine (exp_le_exp.mpr (show 1-M/800 ≤ -1 by nlinarith)).trans ?_
    rw [exp_neg,one_div];exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr exp_one_gt_two.le
  change 1/2 ≤ (sample design (m^4)).real {x | regular m j x}
  linarith

end NonparametricBayes.RidgeRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixingMass
public import NonparametricBayes.Mixture.ThinBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Superexponentially small neighborhoods under a thin DP base
GV (2017), Proposition 9.14, pp. 246–248. The argument only
needs two lower bounds on the true law and the DP first moment.
Positive variances may depend on the realized mixing law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology
namespace NonparametricBayes
open Hellinger

def mixingCut (n : ℕ) := √(2*log (n:ℝ))

def mixingRadius (n : ℕ) := (n:ℝ)^(-(1:ℝ)/1024)

theorem tendsto_mixingCut : Tendsto mixingCut atTop atTop :=
  tendsto_sqrt_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two)

theorem sq_mixingCut_eq {n : ℕ} (hn : 1 ≤ n) :
    mixingCut n ^ 2 = 2*log (n:ℝ) :=
  sq_sqrt (mul_nonneg zero_le_two (log_nonneg (by exact_mod_cast hn)))

theorem mixingRadius_eq {n : ℕ} (hn : 1 ≤ n) :
    mixtureThreshold (mixingCut n) = mixingRadius n := by
  have hn' : 0 < n := hn
  rw [mixtureThreshold,sq_mixingCut_eq hn,mixingRadius,rpow_def_of_pos (by positivity)]
  congr 1
  ring

theorem thinBase_cut_le {n : ℕ} (hn : 1 ≤ n) :
    thinBase.real (Ici (mixingCut n))/mixtureThreshold (mixingCut n) ≤ exp (-((n:ℝ)^2)/2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hh := thinBase_le (show 0 ≤ mixingCut n from sqrt_nonneg _)
  have he : exp (mixingCut n^2) = (n:ℝ)^2 := by
    rw [sq_mixingCut_eq hn,show 2*log (n:ℝ) = log n+log n by ring,exp_add,exp_log hn',pow_two]
  rw [he] at hh
  rw [mixtureThreshold,sq_mixingCut_eq hn]
  refine (div_le_div_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_sub,exp_le_exp]
  nlinarith [log_le_sub_one_of_pos hn',sq_nonneg ((n:ℝ)-1)]

theorem BroadTarget.eventually_thin_prior_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hp : BroadTarget P)
    {D : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure D]
    (hd : @IsDirichletProcess ℝ _ thinBase isFiniteMeasure_thinBase D _)
    {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsProbabilityMeasure G]
    (v : ProbabilityMeasure ℝ × Ω → ℝ≥0) (hv : ∀ a, 0 < v a) :
    ∀ᶠ n : ℕ in atTop,
      (D.prod G).real {a | √(hellingerSq P (normalLocationLaw a.1 (v a))).toReal ≤ mixingRadius n} ≤
        (thinBase.real univ)⁻¹*exp (-((n:ℝ)^2)/2) := by
  have hi := isFiniteMeasure_thinBase
  filter_upwards
      [tendsto_mixingCut.eventually (hp.eventually_dp_mass_le hd G v hv),eventually_ge_atTop 1]
    with n hh hn
  rw [← mixingRadius_eq hn]
  refine hh.trans ?_
  rw [div_right_comm,div_eq_inv_mul _ (thinBase.real univ)]
  exact mul_le_mul_of_nonneg_left (thinBase_cut_le hn) (inv_nonneg.mpr measureReal_nonneg)

end NonparametricBayes

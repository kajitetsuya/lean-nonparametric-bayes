/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ResidualLaw
public import NonparametricBayes.Fractional.FractionalContraction

/-! # The variance alternative in the fractional contraction theorem
Bhattacharya, Pati, and Yang (2019), p. 47, remark before Theorem 3.1.
Take n = 1, ε² = 72, D = 2, t = 1/72, and α = 71/72. The model
contains the truth, the moment witness, and a remote alternative.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.CenteredExample
open NonparametricBayes.Hellinger NonparametricBayes.ResidualExample

def remote : Measure (Fin 3) :=
  ENNReal.ofReal (Real.exp (-150)) • trueLaw +
    ENNReal.ofReal (1 - Real.exp (-150)) • Measure.dirac 2

instance isProbabilityMeasure_remote : IsProbabilityMeasure remote := by
  have h := Real.exp_le_one_iff.mpr (by norm_num : (-150:ℝ) ≤ 0)
  constructor
  simp only [remote,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr h),add_sub_cancel,ENNReal.ofReal_one]

/-- The three laws of the example: the truth, the moment witness, and a remote alternative. -/
def model (θ : Fin 3) : Measure (Fin 3) :=
  if θ = 0 then trueLaw else if θ = 1 then alternative 8 else remote

instance isProbabilityMeasure_model (θ : Fin 3) : IsProbabilityMeasure (model θ) := by
  unfold model
  split_ifs <;> infer_instance

/-- The prior that gives the moment witness mass `exp (-72)` and the remote alternative the
remaining mass. -/
def prior : Measure (Fin 3) :=
  ENNReal.ofReal (Real.exp (-72)) • Measure.dirac 1 +
  ENNReal.ofReal (1 - Real.exp (-72)) • Measure.dirac 2

instance isProbabilityMeasure_prior : IsProbabilityMeasure prior := by
  have h := Real.exp_le_one_iff.mpr (by norm_num : (-72:ℝ) ≤ 0)
  constructor
  simp only [prior,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr h),add_sub_cancel,ENNReal.ofReal_one]

/-- The parameters whose Kullback–Leibler divergence and centered second log moment are both at
most `72`. -/
def centeredBall : Set (Fin 3) :=
  {θ | ∃ h : FiniteKL trueLaw (model θ), (kl trueLaw (model θ)).toReal ≤ 72 ∧
    centeredLogMoment trueLaw (model θ) 2 h ≤ ENNReal.ofReal 72}

theorem le_centered_mass : ENNReal.ofReal (Real.exp (-72)) ≤ prior centeredBall := by
  have he : (1 : Fin 3) ∈ centeredBall := by
    change ∃ h : FiniteKL trueLaw (alternative 8), (kl trueLaw (alternative 8)).toReal ≤ 72 ∧
      centeredLogMoment trueLaw (alternative 8) 2 h ≤ ENNReal.ofReal 72
    obtain ⟨h,h1,h2⟩ := exists_toReal_kl_eq_info 8
    refine ⟨h,?_,?_⟩
    · rw [h1];norm_num [info]
    · rw [h2];apply ENNReal.ofReal_le_ofReal;norm_num
  refine le_trans ?_ (measure_mono (singleton_subset_iff.mpr he))
  simp [prior]

/-- The probability of the point `x` under the parameter `θ`. -/
def density (x θ : Fin 3) := model θ {x}

def ref (x : Fin 3) := trueLaw {x}

/-- The fractional power `71/72`. -/
def a : ℝ := 71/72

theorem weight_eq {i θ : Fin 3} {v : ℝ} (hi : trueLaw {i} = ENNReal.ofReal (1/2))
    (hv : model θ {i} = ENNReal.ofReal (price v)) :
    relativePower density ref a i θ = ENNReal.ofReal (Real.exp (-v*a)) := by
  unfold relativePower powerWeight density ref
  rw [hi,hv,ENNReal.toReal_div,ENNReal.toReal_ofReal (price_pos _).le,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),price,
    div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),div_one,Real.exp_mul]

theorem remote_weight_eq {i : Fin 3} (hi : trueLaw {i} = ENNReal.ofReal (1/2)) (hne : (2:Fin 3) ≠ i)
    :
    relativePower density ref a i 2 = ENNReal.ofReal (Real.exp (-150*a)) := by
  apply weight_eq hi
  change remote {i} = _
  simp only [remote,add_apply,smul_apply,smul_eq_mul,hi,Measure.dirac_apply,
    Set.indicator_apply,mem_singleton_iff,hne,ite_false,mul_zero,add_zero]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,price,mul_one_div]

/-- The parameters whose relative divergence from the truth is at least `(2 + 3 * t) * 72 / (1 -
a)` with `t = 1/72`. -/
def tail : Set (Fin 3) :=
  {θ | (↑(((2+3*(1/72))*72)/(1-a)) : EReal) ≤ relativeDivergence trueLaw density ref a θ}

theorem two_mem_tail : (2 : Fin 3) ∈ tail := by
  apply (one_sub_le_affinityDivergence_iff (by norm_num [a] : a < 1) _).mpr
  have h0 := remote_weight_eq trueLaw_zero (by decide)
  have h1 := remote_weight_eq trueLaw_one (by decide)
  rw [trueLaw]
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac,
    lintegral_dirac,smul_eq_mul,smul_eq_mul,h0,h1,← add_mul,
    ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by norm_num [a]))

end NonparametricBayes.CenteredExample

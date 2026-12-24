/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.FractionalAtoms

/-! # Independent finite counterexamples to the fractional bound
GV (2017), Theorem 8.43, pp. 227–228. The first sets γ=0.
The second sets β=1/2. Each model has two parameters and two
observations, including the external truth as a model member.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

def printedLoss (P Q : Measure Bool) (a β α : ℝ) :=
  ∫⁻ x, ∫⁻ θ, negativeLogTransform P (twoModels P Q θ) β ∂powerPosterior P Q a α x ∂P

def printedBall (P Q : Measure Bool) (ε : ℝ) :=
  {θ | kl P (twoModels P Q θ) < ENNReal.ofReal (ε^2)}

theorem printedLoss_lower (P Q : Measure Bool) (a β α : ℝ) :
    negativeLogTransform P Q β * powerPosterior P Q a α true {true} * P {true} ≤
      printedLoss P Q a β α := by
  unfold printedLoss
  rw [lintegral_fintype,Fintype.sum_bool,lintegral_fintype,Fintype.sum_bool]
  exact le_trans (mul_le_mul' le_self_add le_rfl) le_self_add

theorem printedBall_only_truth (P Q : Measure Bool) [IsProbabilityMeasure P]
    {ε : ℝ} (he : 0 < ε) (h : ENNReal.ofReal (ε^2) ≤ kl P Q) :
    printedBall P Q ε = {false} := by
  ext θ
  cases θ
  · simp [printedBall,twoModels,kl,InformationTheory.klDiv_self, ENNReal.ofReal_pos.mpr
      (sq_pos_of_pos he)]
  simp [printedBall,twoModels,h.not_gt]

theorem log_half_power (n : ℕ) : Real.log (((1:ℝ)/2)^n) = -(n*Real.log 2) := by
  rw [Real.log_pow,one_div,Real.log_inv,mul_neg]

theorem log_two_lower : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

/-- γ = 0, β = α = 1/8, ε = 1. The prior penalty already has the
correct coefficient, leaving only the argument reversal. -/
theorem orientation_obstruction :
    let P := Measure.dirac true
    let Q := coin ((1/2)^8)
    let a : ℝ := 1/2
    ENNReal.ofReal (1/8 - Real.log ((coin a).real (printedBall P Q 1))) <
      printedLoss P Q a (1/8) (1/8) := by
  intro P Q a
  let p : ℝ := (1/2)^8
  have hp : p ∈ Ioo (0:ℝ) 1 := by norm_num [p]
  have hu : Q {true} = ENNReal.ofReal p := coin_true ⟨hp.1.le,hp.2.le⟩
  have hn := hu.trans_ne (ENNReal.ofReal_pos.mpr hp.1).ne'
  have hk : ENNReal.ofReal (1^2:ℝ) ≤ kl P Q := by
    rw [← ENNReal.ofReal_toReal (point_finiteKL hn).ne,point_kl hn,hu,ENNReal.toReal_ofReal hp.1.le]
    unfold p
    rw [log_half_power]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    linarith [log_two_lower]
  have hw := printedBall_only_truth P Q zero_lt_one hk
  have ht : P {true} = 1 := by simp [P]
  have hq : p^((1:ℝ)/8) = 1/2 := by
    unfold p
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  refine lt_of_lt_of_le ?_ (printedLoss_lower P Q a _ _)
  rw [hw,measureReal_def,coin_false (by norm_num [a]),
    ENNReal.toReal_ofReal (by norm_num [a]),
    powerPosterior_atom P Q (by norm_num [a]) (by rw [ht];simp),
    ht,mul_one,hu,ENNReal.toReal_ofReal hp.1.le,hq,ENNReal.toReal_one,Real.one_rpow]
  have hd := point_transform_log hp (by constructor <;> norm_num : (1/8:ℝ) ∈ Ioo 0 1)
  change negativeLogTransform P Q _ = _ at hd
  rw [hd]
  unfold p a
  rw [log_half_power,show (1:ℝ)-1/2=1/2 by norm_num,show Real.log (1/2) = -Real.log 2 by rw [one_div,Real.log_inv]]
  have hl := log_two_lower
  rw [← ENNReal.ofReal_mul (by push_cast; linarith)]
  apply (ENNReal.ofReal_lt_ofReal_iff ?_).mpr
  · norm_num; linarith
  · norm_num; linarith

/-- β = 1/2, γ = 7, α = 15/16, ε = 1/2048. At the symmetric
order the only discrepancy is the coefficient of the prior penalty. -/
theorem penalty_obstruction :
    let p : ℝ := (1/2)^16
    let P := coin p
    let Q := Measure.dirac true
    let ε : ℝ := 1/2048
    ENNReal.ofReal (8*(15/16)*ε^2 - Real.log ((coin p).real (printedBall P Q ε))) <
      printedLoss P Q p (1/2) (15/16) := by
  intro p P Q ε
  have hp : p ∈ Ioo (0:ℝ) 1 := by norm_num [p]
  have hpp : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.le⟩
  have ht : P {true} = ENNReal.ofReal p := coin_true hpp
  have hq : Q {true} = 1 := by simp [Q]
  have hh : ¬ P ≪ Q := by
    intro h
    have h0 : P {false} = 0 := h (by simp [Q])
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).ne' ((coin_false hpp).symm.trans h0)
  have hk : kl P Q = ∞ := InformationTheory.klDiv_of_not_ac hh
  have hw := printedBall_only_truth P Q (show 0 < ε by norm_num [ε]) (by rw [hk];exact le_top)
  have hd : negativeLogTransform P Q (1/2) = ENNReal.ofReal ((1-1/2)*(-Real.log p)) := by
    have h1 : hellingerTransform P Q (1/2) = hellingerTransform Q P (1/2) := by
      rw [transform_symm P Q,show (1:ℝ)-1/2=1/2 by norm_num]
    rw [negativeLogTransform,h1]
    exact point_transform_log hp (by constructor <;> norm_num)
  have hu : p^((15:ℝ)/16) = (1/2)^15 := by
    unfold p
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
      show (↑(16:ℕ):ℝ)*(15/16) = ↑(15:ℕ) by norm_num,Real.rpow_natCast]
  refine lt_of_lt_of_le ?_ (printedLoss_lower P Q p _ _)
  rw [hw,measureReal_def,coin_false hpp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le),hd,
    powerPosterior_atom P Q hp (by rw [ht,ENNReal.toReal_ofReal hp.1.le];exact hp.1),
    ht,hq,ENNReal.toReal_ofReal hp.1.le,hu,ENNReal.toReal_one,Real.one_rpow]
  have hl := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hp.2)
  unfold p ε at *
  rw [log_half_power]
  have h2 := log_two_lower
  rw [← ENNReal.ofReal_mul (by push_cast;linarith),
    ← ENNReal.ofReal_mul (mul_nonneg (by push_cast;linarith) (by positivity))]
  apply (ENNReal.ofReal_lt_ofReal_iff ?_).mpr
  · norm_num at hl ⊢
    linarith
  · norm_num
    linarith

end NonparametricBayes.Examples

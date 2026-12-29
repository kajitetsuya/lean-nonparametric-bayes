/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalDraw
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Marks that are jumps of the cumulative hazard function
GV (2017), Theorem 13.15, p. 409, and Theorem 13.32, p. 424. A point (x,s) is a jump of size s of the cumulative hazard function at time x, and -log(1-s) is the jump of the negative log-survival function. For these marks, the likelihood of the marks and the tilt of the intensity have the form of the book.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.HazardMarks
open FinitePoisson HazardSums CensoredData SurvivalWeights SurvivalDraw

/-- The jump of the negative log-survival function at a jump s of the cumulative hazard function. -/
def logSize (s : ℝ) : ℝ≥0∞ := if s < 1 then ENNReal.ofReal (-Real.log (1-s)) else ⊤

/-- The jump sizes as a function of the point. -/
def logJump (z : ℝ × ℝ) : ℝ≥0∞ := logSize z.2

theorem measurable_logSize : Measurable logSize :=
  Measurable.ite measurableSet_Iio (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.ennreal_ofReal measurable_const

theorem measurable_logJump : Measurable logJump := measurable_logSize.comp measurable_snd

/-- The survival probability at a jump with a multiplier r. -/
theorem expNeg_logSize (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : expNeg (r*logSize s) = ENNReal.ofReal ((1-s)^(r : ℝ)) := by
  rcases hs.2.lt_or_eq with h | h
  · have h₁ : 0 < 1-s := sub_pos.mpr h
    have h₂ : 0 ≤ -Real.log (1-s) := neg_nonneg.mpr (Real.log_nonpos h₁.le (by linarith [hs.1]))
    rw [logSize,ite_eq_left h,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul r.coe_nonneg,expNeg_ofReal (mul_nonneg r.coe_nonneg h₂),Real.rpow_def_of_pos h₁]
    congr 2
    ring
  · subst h
    rw [logSize,ite_eq_right (lt_irrefl _),sub_self]
    by_cases hr : r = 0
    · subst hr
      simp [expNeg_zero]
    · rw [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hr),expNeg_top,Real.zero_rpow (NNReal.coe_ne_zero.mpr hr),ENNReal.ofReal_zero]

theorem one_sub_expNeg_eq (r : ℝ≥0) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    1-expNeg (r*logJump z) = ENNReal.ofReal (1-(1-z.2)^(r : ℝ)) := by
  rw [logJump,expNeg_logSize r hz,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)]

/-- The failure probability at a jump of the cumulative hazard function is its size. -/
theorem chance_self {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) : chance logJump z = ENNReal.ofReal z.2 := by
  have h := one_sub_expNeg_eq 1 hz
  rw [ENNReal.coe_one,one_mul,NNReal.coe_one,Real.rpow_one,sub_sub_cancel] at h
  exact h

variable {Θ : Type*} {n : ℕ} (e : Fin n → Θ → ℝ≥0)

/-- The jump sizes for observation i with the multiplier e i θ. -/
def scaledJump (i : Fin n) (q : Θ × (ℝ × ℝ)) : ℝ≥0∞ := e i q.1*logJump q.2

open Classical in
/-- The likelihood of survival at a point: the product of (1-s)^(e i θ) over the observations at risk. -/
theorem tilt_eq (d : Fin n → ℝ × Bool) (θ : Θ) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    expNeg (riskSum (scaledJump e) ((d,θ),z)) = ENNReal.ofReal (∏ i, if AtRisk (d i) z.1 then (1-z.2)^(e i θ : ℝ) else 1) := by
  have h₀ : 0 ≤ 1-z.2 := sub_nonneg.mpr hz.2
  rw [riskSum,expNeg_sum,ENNReal.ofReal_prod_of_nonneg fun i _ => by split_ifs <;> positivity]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold riskSize
  split_ifs with h
  · exact expNeg_logSize _ hz
  · rw [expNeg_zero,ENNReal.ofReal_one]

open Classical in
/-- The likelihood of the mark at a point: the product of 1-(1-s)^(e i θ) over the failures at this time and of (1-s)^(e i θ) over the other observations at risk. -/
theorem weight_eq (d : Fin n → ℝ × Bool) (θ : Θ) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    markWeight (scaledJump e) ((d,θ),z) = ENNReal.ofReal ((∏ i, if (d i).2 = true ∧ (d i).1 = z.1 then 1-(1-z.2)^(e i θ : ℝ) else 1)*∏ i, if AtRisk (d i) z.1 then (1-z.2)^(e i θ : ℝ) else 1) := by
  have h₀ : 0 ≤ 1-z.2 := sub_nonneg.mpr hz.2
  have h₁ (i : Fin n) : 0 ≤ 1-(1-z.2)^(e i θ : ℝ) := sub_nonneg.mpr (Real.rpow_le_one h₀ (by linarith [hz.1]) (NNReal.coe_nonneg _))
  have h₂ : ∀ i ∈ Finset.univ, 0 ≤ if (d i).2 = true ∧ (d i).1 = z.1 then 1-(1-z.2)^(e i θ : ℝ) else 1 := fun i _ => by
    split_ifs
    · exact h₁ i
    · exact zero_le_one
  rw [markWeight,tilt_eq e d θ hz,ENNReal.ofReal_mul (Finset.prod_nonneg h₂),
      ENNReal.ofReal_prod_of_nonneg h₂]
  congr 1
  unfold hits hit
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · exact one_sub_expNeg_eq (e i θ) hz
  · exact ENNReal.ofReal_one.symm

open Classical in
/-- The number of failures at time x. -/
def deaths (d : Fin n → ℝ × Bool) (x : ℝ) : ℕ := (Finset.univ.filter fun i => (d i).2 = true ∧ (d i).1 = x).card

open Classical in
/-- The number of observations that are at risk at time x: the recorded time is at least x. -/
def atRisk (d : Fin n → ℝ × Bool) (x : ℝ) : ℕ := (Finset.univ.filter fun i => x ≤ (d i).1).card

open Classical in
/-- The observations at risk consist of the failures at this time and of the observations that survive this time. -/
theorem atRisk_eq_deaths (d : Fin n → ℝ × Bool) (x : ℝ) : atRisk d x =
    deaths d x+(Finset.univ.filter fun i => AtRisk (d i) x).card := by
  rw [atRisk,deaths,← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inr (Or.inl h)
      · cases hi : (d i).2 with
        | true => exact Or.inl ⟨rfl,h.symm⟩
        | false => exact Or.inr (Or.inr ⟨h,hi⟩)
    · rintro (h | h | h)
      · exact h.2.ge
      · exact h.le
      · exact h.1.le
  · refine Finset.disjoint_filter.mpr fun i _ h h' => ?_
    rcases h' with h' | h'
    · exact h'.ne h.2.symm
    · exact Bool.false_ne_true (h'.2.symm.trans h.1)

theorem deaths_le (d : Fin n → ℝ × Bool) (x : ℝ) : deaths d x ≤ atRisk d x :=
    (atRisk_eq_deaths d x).symm ▸ Nat.le_add_right _ _

/-- Without multipliers, the likelihood of survival is (1-s)^(Y-ΔN). -/
theorem tilt_one_eq (d : Fin n → ℝ × Bool) (θ : Θ) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    expNeg (riskSum (scaledJump fun (_ : Fin n) (_ : Θ) => 1) ((d,θ),z)) = ENNReal.ofReal ((1-z.2)^(atRisk d z.1-deaths d z.1)) := by
  classical
  rw [tilt_eq _ d θ hz]
  congr 1
  simp only [NNReal.coe_one,Real.rpow_one]
  rw [← Finset.prod_filter,Finset.prod_const,atRisk_eq_deaths,Nat.add_sub_cancel_left]

/-- Without multipliers, the likelihood of the mark is s^ΔN (1-s)^(Y-ΔN). -/
theorem weight_one_eq (d : Fin n → ℝ × Bool) (θ : Θ) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    markWeight (scaledJump fun (_ : Fin n) (_ : Θ) => 1) ((d,θ),z) = ENNReal.ofReal (z.2^deaths d z.1*(1-z.2)^(atRisk d z.1-deaths d z.1)) := by
  classical
  rw [weight_eq _ d θ hz]
  congr 1
  simp only [NNReal.coe_one,Real.rpow_one,sub_sub_cancel]
  rw [← Finset.prod_filter,Finset.prod_const,← Finset.prod_filter,Finset.prod_const,
      atRisk_eq_deaths,Nat.add_sub_cancel_left]
  rfl

end NonparametricBayes.HazardMarks

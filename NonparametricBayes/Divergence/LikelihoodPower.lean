/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogBalance

/-! # Power moments of the forward likelihood ratio
GV (2017), Lemma B.2, p. 518. Extended formulation with the singular case.
-/
@[expose] public section
open MeasureTheory Set Real InformationTheory
open scoped ENNReal Classical
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- For positive orders a singular component contributes infinity. -/
noncomputable def likelihoodPower (P Q : Measure X) (b : ℝ) : ℝ≥0∞ :=
  if P ≪ Q then ∫⁻ x, ENNReal.ofReal ((P.rnDeriv Q x).toReal ^ b) ∂P else ∞

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem likelihoodPower_of_ac (h : P ≪ Q) (b : ℝ) :
    likelihoodPower P Q b = ∫⁻ x, ENNReal.ofReal (exp (b * llr P Q x)) ∂P := by
  rw [likelihoodPower,ite_eq_left h]
  apply lintegral_congr_ae
  filter_upwards [exp_llr_of_ac P Q h] with x hx
  rw [mul_comm,Real.exp_mul,hx]

/-- The radius may exceed the actual Hellinger distance. In particular
one can take equality whenever the distance is positive. -/
theorem power_comparison (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hh : hellingerSq P Q ≤ ENNReal.ofReal (r^2))
    (hs : ENNReal.ofReal (r^2) ≤ ENNReal.ofReal (exp (-2)) * likelihoodPower P Q b) :
    let A := likelihoodPower P Q b
    let D := if A = ∞ then ∞ else
      ENNReal.ofReal (1 + (max 0 (-log r) + max 0 (log A.toReal))/b)
    kl P Q ≤ 4 * ENNReal.ofReal (r^2) * D ∧
    logMoment P Q 2 ≤ 13 * ENNReal.ofReal (r^2) * D^2 := by
  intro A D
  by_cases ht : A = ∞
  · have hd : D = ∞ := ite_eq_left ht
    rw [hd, ENNReal.mul_top (by positivity),ENNReal.top_pow (by norm_num),
      ENNReal.mul_top (by positivity)]
    exact ⟨le_top,le_top⟩
  have ha : P ≪ Q := by
    by_contra hn
    exact ht (by simp [A,likelihoodPower,hn])
  have he : ENNReal.ofReal A.toReal = likelihoodPower P Q b := ENNReal.ofReal_toReal ht
  rw [← he,← ENNReal.ofReal_mul (exp_pos _).le] at hs
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hs
  have hm := he.ge
  rw [likelihoodPower_of_ac ha] at hm
  obtain ⟨hi,hk,hv⟩ := logarithmic_comparison ha hr hb h hh hm
  let d := 1 + (max 0 (-log r) + max 0 (log A.toReal))/b
  have hd : D = ENNReal.ofReal d := ite_eq_right ht
  have hp : 0 ≤ d := by unfold d; positivity
  have hkl : (klDiv P Q).toReal ≤ 4*r^2*d := by
    rw [toReal_klDiv ha hi]
    change (∫ x, llr P Q x ∂P) ≤ 4*r^2*d + P.real univ - Q.real univ at hk
    linarith
  have hk' := ENNReal.ofReal_le_ofReal hkl
  rw [ENNReal.ofReal_toReal (klDiv_ne_top_iff.mpr ⟨ha,hi⟩)] at hk'
  rw [hd]
  constructor
  · refine hk'.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  · refine hv.trans_eq ?_
    change ENNReal.ofReal (13*r^2*d^2) = _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 13),
      ENNReal.ofReal_pow hp]
    norm_num

end NonparametricBayes

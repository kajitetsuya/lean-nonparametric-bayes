/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.RatioCap
public import NonparametricBayes.Testing.IID

/-! # Why a closed evidence threshold needs positive witness mass
GV (2017), Problem 8.6, (8.58), p. 230. A one-point model giving zero
mass to a sure event under the truth suffices, for every positive sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem likelihoodCap_mul_hellingerSq_eq_top {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : ¬ P ≪ Q) :
    likelihoodCap P Q * hellingerSq P Q = ∞ := by
  have ht : likelihoodCap P Q = ∞ := by simp [likelihoodCap,h]
  have hd : hellingerSq P Q ≠ 0 := fun he => (cap_lt_top_of_hellinger_zero he).ne ht
  rw [ht,ENNReal.top_mul hd]

/-- The sole model law is singular to the truth. The set specified in
Problem 8.6 is empty, and zero evidence occurs almost surely. -/
theorem null_witness_failure {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    let P : Measure Bool := Measure.dirac true
    let Q : Measure Bool := Measure.dirac false
    let π : Measure Unit := Measure.dirac ()
    let K := Kernel.const Unit (sampleLaw Q n)
    let W := {_θ : Unit | likelihoodCap P Q * hellingerSq P Q ≤ ENNReal.ofReal (ε^2)}
    π W = 0 ∧ sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) ≤
      ENNReal.ofReal (Real.exp (-(3*n*ε^2))) * π W} = 1 := by
  intro P Q π K W
  have ha : ¬ P ≪ Q := by
    intro h
    have : P {true} = 0 := h (by simp [Q])
    simp [P] at this
  have hw : W = ∅ := by
    simp [W,likelihoodCap_mul_hellingerSq_eq_top ha,ENNReal.ofReal_ne_top]
  have hs : sampleLaw Q n ⟂ₘ sampleLaw P n := by
    let i : Fin n := ⟨0,hn⟩
    let s := ({true} : Set Bool)
    have hm : MeasurableSet s := measurableSet_singleton _
    refine ⟨(fun x => x i) ⁻¹' s, (measurable_pi_apply i) hm,?_,?_⟩
    · rw [(measurePreserving_eval (fun _ : Fin n => Q) i).measure_preimage hm.nullMeasurableSet]
      simp [Q,s]
    rw [← preimage_compl,
      (measurePreserving_eval (fun _ : Fin n => P) i).measure_preimage hm.compl.nullMeasurableSet]
    simp [P,s]
  rw [hw,measure_empty,mul_zero]
  refine ⟨rfl,?_⟩
  have he : (fun x => ratio (sampleLaw P n) K x ()) =ᵐ[sampleLaw P n] 0 :=
    (ratio_ae _ _ _).trans ((Measure.rnDeriv_eq_zero _ _).mpr hs)
  refine (measure_congr (t := univ) ?_).trans measure_univ
  filter_upwards [he] with x hx
  simp [π,hx]

end NonparametricBayes

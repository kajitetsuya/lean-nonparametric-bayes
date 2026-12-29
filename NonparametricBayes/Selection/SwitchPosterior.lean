/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SwitchExperiment

/-! # Posterior mass of the selected long direction
Rousseau and Szabó, arXiv:1504.04814v3, (2.11), PDF p. 10.
For each label the posterior is a regular conditional distribution.
Every ordinary token has positive predictive mass at its winning
label, so changing posterior versions cannot change the obstruction.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes.SwitchGrid

attribute [local instance] discreteOption measurableSingletonClass_option
    isProbabilityMeasure_tokenLaw isMarkovKernel_experiment

variable {k : ℕ} [NeZero k] {r : ℝ} {α : ℝ≥0∞}

theorem isProbabilityMeasure_prior [MeasurableSpace Space] (r : ℝ) (ha : α ≤ 1) (l : Fin k) :
    IsProbabilityMeasure (prior r α l) := by
  have hi : IsProbabilityMeasure (draw k α) := isProbabilityMeasure_atomMix α none (tokenLaw k) ha
  constructor
  rw [prior,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

variable [MeasurableSpace Space] [BorelSpace Space]

def switchUpdate (hr : 0 < r) (ha : α ≤ 1) (l : Fin k) :=
  let _ := isProbabilityMeasure_prior r ha l
  updateKernel (prior r α l) (like r) (like_measurable k hr) (Kernel.const _ (Measure.dirac 0))

theorem isPosterior_switchUpdate_correct (hr : 0 < r) (ha : α ≤ 1) (l : Fin k) :
    let _ := isProbabilityMeasure_prior r ha l
    let _ : IsMarkovKernel (switchUpdate hr ha l) := by unfold switchUpdate; infer_instance
    IsPosterior (prior r α l) (experiment k hr) (switchUpdate hr ha l) := by
  intro hp hQ
  exact isPosterior_updateKernel (K := experiment k hr) (ν := Measure.count)
    (like_measurable k hr) (ae_of_all _ fun x => experiment_eq_withDensity_count hr x) _

omit [NeZero k] in
theorem winner_joint_eq (hr : 0 < r) (_hu : 3*r < 1)
    (α : ℝ≥0∞) (j : Fin k) {A : Set Space} (ha : MeasurableSet A)
    (hz : (0:Space) ∉ A) (hf : emit r j (some j) ∈ A) :
    (∫⁻ θ in A, like r (some j) θ ∂prior r α j) = (1-α)*(k:ℝ≥0∞)⁻¹ := by
  have hm : Measurable (like r (some j)) := (experiment k hr).measurable_coe (measurableSet_singleton _)
  have he : (fun i => A.indicator (like r (some j)) (emit r j (some i))) =
      ({j} : Set (Fin k)).indicator 1 := by
    ext i
    by_cases hi : i = j
    · subst i
      rw [indicator_of_mem hf,like_eq_ite hr]
      simp [chance]
    by_cases hx : emit r j (some i) ∈ A
    · rw [indicator_of_mem hx,like_eq_ite hr]
      simp [hi]
    simp [hx,hi]
  rw [← lintegral_indicator ha,prior_integral _ _ (hm.indicator ha),indicator_of_notMem hz,
    mul_zero,zero_add,he,lintegral_indicator_one (measurableSet_singleton _),uniformOn_univ,
    Measure.count_singleton,Fintype.card_fin,one_div]

theorem posterior_winner_eq (hr : 0 < r) (hu : 3*r < 1) (ha : α ≤ 1)
    (j : Fin k) {R : Kernel (Token k) Space} [IsMarkovKernel R]
    (hR : let _ := isProbabilityMeasure_prior r ha j; IsPosterior (prior r α j) (experiment k hr) R)
    {A : Set Space} (hA : MeasurableSet A) (hz : (0:Space) ∉ A) (hf : emit r j (some j) ∈ A) :
    R (some j) A = 1-α := by
  have hp := isProbabilityMeasure_prior r ha j
  have hh : IsPosterior (prior r α j) (experiment k hr) R := hR
  have he := congrArg (fun μ : Measure (Token k) => μ {some j}) (hh.restrict_prior_eq hA)
  have hj := measurableSet_singleton (some j)
  rw [withDensity_apply _ hj,lintegral_singleton,Measure.bind_apply hj
    (experiment k hr).aemeasurable,Measure.bind_apply hj (experiment k hr).aemeasurable] at he
  change R (some j) A * evidence r α j (some j) =
    ∫⁻ θ in A, like r (some j) θ ∂prior r α j at he
  rw [evidence_winner_eq hr hu ha,winner_joint_eq hr hu _ _ hA hz hf] at he
  exact (ENNReal.mul_left_inj (ENNReal.inv_pos.mpr (by finiteness)).ne'
    (ENNReal.inv_lt_top.mpr (show 0 < (k:ℝ≥0∞) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k))).ne).mp he

end NonparametricBayes.SwitchGrid

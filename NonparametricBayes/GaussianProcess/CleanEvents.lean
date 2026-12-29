/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RobustLaw

/-! # Uniform clean-sample envelopes without selection of a mask
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1–2. The clean observation consists of a covariate
and an independent standard innovation. The event can be used
simultaneously for every allowable corruption.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

open Hellinger

variable {X : Type*} [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {n : ℕ} {B : ℝ}
attribute [local instance] isProbabilityMeasure_cleanLaw

theorem tail_one_le (hb : 0 ≤ B) :
    gaussianReal 0 1 {z | B < |z|} ≤ ENNReal.ofReal (2*exp (-(B^2/2))) := by

  let f := fun (a z : ℝ) => ENNReal.ofReal (exp (normalScore a z + -(B^2/2)))
  have h (z) (hz : z ∈ {z : ℝ | B < |z|}) : 1 ≤ f B z + f (-B) z := by
    change B < |z| at hz
    rcases lt_abs.mp hz with h|h
    · refine le_trans ?_ le_self_add
      exact ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr (by
        unfold normalScore;linarith [mul_le_mul_of_nonneg_left h.le hb]))
    refine le_trans ?_ le_add_self
    exact ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr (by
      unfold normalScore;linarith [mul_le_mul_of_nonneg_left h.le hb]))
  have hh : Measurable (fun z : ℝ => f B z + f (-B) z) := by unfold f normalScore;fun_prop
  refine (meas_le_lintegral₀ hh.aemeasurable h).trans_eq ?_
  rw [lintegral_add_left (show Measurable (f B) by unfold f normalScore;fun_prop)]
  unfold f
  rw [normal_eq,normal_eq,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    two_mul]


def calm (n : ℕ) (B : ℝ) (X : Type*) :=
  {x : Fin n → X × ℝ | ∀ i, |(x i).2| ≤ B}

theorem measurableSet_calm : MeasurableSet (calm n B X) := by
  simp only [calm,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem calm_error_le (G : Measure X) [IsProbabilityMeasure G] (n : ℕ) (hb : 0 ≤ B) :
    sampleLaw (cleanLaw G) n (calm n B X)ᶜ ≤
      ENNReal.ofReal (n*(2*exp (-(B^2/2)))) := by
  let A := {z : ℝ | B < |z|}
  let E := fun i : Fin n => {x : Fin n → X × ℝ | (x i).2 ∈ A}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have he : (calm n B X)ᶜ ⊆ ⋃ i, E i := by
    intro x hx
    simp only [calm,mem_compl_iff,mem_ofPred_eq] at hx
    push Not at hx
    exact mem_iUnion.mpr hx
  have hh (i : Fin n) :
      MeasurePreserving (fun x : Fin n → X × ℝ => (x i).2)
        (sampleLaw (cleanLaw G) n) (gaussianReal 0 1) :=
    measurePreserving_snd.comp (measurePreserving_eval _ i)
  refine (measure_mono he).trans ((measure_iUnion_le E).trans ?_)
  have hx (i) : sampleLaw (cleanLaw G) n (E i) = gaussianReal 0 1 A :=
    (hh i).measure_preimage ha.nullMeasurableSet
  simp_rw [hx]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl (tail_one_le hb)

theorem lintegral_cleanLaw_eq_one {a : X → ℝ} (ha : Measurable a) :
    (∫⁻ z, ENNReal.ofReal (exp (normalScore (a z.1) z.2)) ∂cleanLaw G) = 1 := by
  rw [cleanLaw,lintegral_prod _ (by unfold normalScore;fun_prop)]
  have he (x : X) :
      (∫⁻ z, ENNReal.ofReal (exp (normalScore (a x) z)) ∂gaussianReal 0 1) = 1 := by
    simpa using normal_eq (a x) 0
  simp_rw [he]
  simp

end NonparametricBayes.RobustRegression

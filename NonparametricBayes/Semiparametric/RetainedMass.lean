/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalComparison

/-! # Rescaling an unnormalized local marginal
GV (2017), Theorem 12.8, pp. 371–372. The normalization is allowed to depend on the observed data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X : Type*} [MeasurableSpace X] {P S M : Measure X} [IsFiniteMeasure M]
    {f g : X → ℝ≥0∞} {a d c : ℝ}

omit [IsFiniteMeasure M] in
theorem Captures.rescale (h : Captures S M c d) (ha : 0 < a) :
    Captures S (ENNReal.ofReal a • M) (c/a) d := by
  have he (B : Set X) : c/a * (ENNReal.ofReal a • M).real B = c*M.real B := by
    rw [measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le,← measureReal_def]
    field_simp
  exact ⟨div_nonneg h.1 ha.le,h.2.1.trans_eq (he _).symm,fun B hB => (he B).trans_le (h.2.2 B hB)⟩

theorem real_tilt_eq (P : Measure X) {B : Set X} (hB : MeasurableSet B)
    {w : X → ℝ} (hi : Integrable w P) (hp : ∀ x, 0 ≤ w x) :
    (P.withDensity (fun x => ENNReal.ofReal (w x))).real B = ∫ x in B, w x ∂P := by
  rw [measureReal_def,withDensity_apply _ hB,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ hp) hi.integrableOn.aestronglyMeasurable]

theorem isFiniteMeasure_tilt (P : Measure X) {w : X → ℝ} (hi : Integrable w P) :
    IsFiniteMeasure (P.withDensity (fun x => ENNReal.ofReal (w x))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]; exact hi.lintegral_lt_top⟩

def sandwich (P M : Measure X) (A : Set X) (w : X → ℝ) (a κ : ℝ) :=
  ENNReal.ofReal (1-κ) • ((P.withDensity (fun x => ENNReal.ofReal (exp (-(a*w x))))).restrict A)
    ≤ M ∧ M ≤ P.withDensity (fun x => ENNReal.ofReal (exp (a*w x)))

theorem sandwich.localBounds {w : X → ℝ} {A : Set X} {κ : ℝ}
    (h : sandwich P M A w a κ) (hk : κ ≤ 1)
    (hl : Integrable (fun x => exp (-(a*w x))) P) (hu : Integrable (fun x => exp (a*w x)) P)
    (hA : MeasurableSet A) : LocalBounds P M A w a κ := by
  intro B hB
  have := isFiniteMeasure_tilt P hu
  have h₁ := ENNReal.toReal_mono (measure_ne_top M B) (h.1 B)
  have h₂ := ENNReal.toReal_mono (measure_ne_top _ _) (h.2 B)
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hB,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hk),← measureReal_def,real_tilt_eq P (hB.inter hA) hl
      (fun _ => (exp_pos _).le)] at h₁
  change M.real B ≤ (P.withDensity (fun x => ENNReal.ofReal (exp (a*w x)))).real B at h₂
  rw [real_tilt_eq P hB hu (fun _ => (exp_pos _).le)] at h₂
  exact ⟨h₁,h₂⟩

end NonparametricBayes.LocalAsymptoticNormality

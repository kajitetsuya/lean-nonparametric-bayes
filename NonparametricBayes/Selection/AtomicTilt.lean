/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.BootstrapIntegral

/-! # Updating finitely many atoms with real likelihoods
Han, arXiv:1704.07513v3, Equation (2.1), PDF p. 5. Atoms can coincide. All real
observables are integrable and the formula holds pointwise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {Θ I : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Fintype I]

def atomTilt (z : I → Θ) (w : I → ℝ) (L : Θ → ℝ) :=
  atomicMass z (fun i => w i * L (z i) / (∫ f, L f ∂atomicMass z w))

theorem atomic_integrable (z : I → Θ) (w : I → ℝ) (g : Θ → ℝ) :
    Integrable g (atomicMass z w) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_atomTilt (z : I → Θ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {L : Θ → ℝ} (hl : ∀ f, 0 ≤ L f) (he : 0 < ∫ f, L f ∂atomicMass z w) :
    IsProbabilityMeasure (atomTilt z w L) := by
  have hu (i) : 0 ≤ w i * L (z i) / (∫ f, L f ∂atomicMass z w) :=
    div_nonneg (mul_nonneg (hw _) (hl _)) he.le
  constructor
  rw [atomTilt,measure_atomicMass_univ_eq _ hu,← Finset.sum_div,integral_atomicMass_any z hw]
  rw [integral_atomicMass_any z hw] at he
  simp only [smul_eq_mul] at he ⊢
  rw [div_self he.ne',ENNReal.ofReal_one]

theorem integral_atomTilt_eq (z : I → Θ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {L : Θ → ℝ} (hl : ∀ f, 0 ≤ L f) (g : Θ → ℝ) :
    (∫ f, g f ∂atomTilt z w L) =
      (∫ f, g f * L f ∂atomicMass z w)/(∫ f, L f ∂atomicMass z w) := by
  have he : 0 ≤ ∫ f, L f ∂atomicMass z w := integral_nonneg hl
  have hu (i) : 0 ≤ w i * L (z i) / (∫ f, L f ∂atomicMass z w) :=
    div_nonneg (mul_nonneg (hw _) (hl _)) he
  rw [atomTilt,integral_atomicMass_any _ hu,integral_atomicMass_any z hw (fun f => g f*L f),
    Finset.sum_div]
  simp only [smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem measureReal_atomTilt_eq (z : I → Θ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {L : Θ → ℝ} (hl : ∀ f, 0 ≤ L f) {A : Set Θ} (ha : MeasurableSet A) :
    (atomTilt z w L).real A =
      (∫ f in A, L f ∂atomicMass z w)/(∫ f, L f ∂atomicMass z w) := by
  rw [← integral_indicator_one ha,integral_atomTilt_eq z hw hl,← integral_indicator ha]
  have h (f) : A.indicator (1 : Θ → ℝ) f * L f = A.indicator L f := by
    by_cases hf : f ∈ A <;> simp [hf]
  simp_rw [h]

theorem atomTilt_measurable {X : Type*} [MeasurableSpace X] (z : I → Θ)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {L : X → Θ → ℝ} (hl : ∀ f, Measurable fun x => L x f) :
    Measurable (fun x => atomTilt z w (L x)) := by
  have he : Measurable fun x => ∫ f, L x f ∂atomicMass z w := by
    simp_rw [integral_atomicMass_any _ hw,smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (hl _)
  exact (measurable_atomicMass z).comp
    (Measurable.of_eval fun i => (measurable_const.mul (hl _)).div he)

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EnvelopeCenter
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Transfer exponential envelope bounds to random probability measures
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Positive base and normalized exponential moments.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ}
    {C c : ℝ}

/-- The envelope `G` has all positive exponential moments under `α`, bounded by `C * exp (c * s ^
2)`. -/
def EnvelopeTail (α : Measure X) (G : X → ℝ) (C c : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → Integrable (fun x => exp (s*G x)) α ∧
    (∫ x, exp (s*G x) ∂α) ≤ C * exp (c*s^2)

omit [IsFiniteMeasure α] in
theorem EnvelopeTail.integrable (h : EnvelopeTail α G C c) (hm : Measurable G)
    (hp : ∀ x, 0 ≤ G x) : Integrable G α := by
  refine (h 1 one_pos).1.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (hp x),one_mul]
  linarith [add_one_le_exp (G x)]

/-- The same Jensen comparison holds for any law on random probabilities
with the same predictive measure. -/
theorem predictive_exp (hi : Integrable G (sampleOnce X ∘ₘ D)) (hm : Measurable G)
    {s : ℝ} (hs : Integrable (fun x => exp (s*G x)) (sampleOnce X ∘ₘ D)) :
    Integrable (fun p => exp (s*atMeasure G p)) D ∧
    (∫ p, exp (s*atMeasure G p) ∂D) ≤ (∫ x, exp (s*G x) ∂(sampleOnce X ∘ₘ D)) := by
  let g := fun x => exp (s*G x)
  have h : Integrable (atMeasure g) D := by
    have h' := Measure.integrable_integral_norm_of_integrable_comp hs
    simp only [Real.norm_of_nonneg (exp_pos _).le] at h'
    exact h'
  have hle : ∀ᵐ p ∂D, exp (s*atMeasure G p) ≤ atMeasure g p := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi,
      Measure.ae_integrable_of_integrable_comp hs] with p h₁ h₂
    change Integrable G (p : Measure X) at h₁
    change Integrable g (p : Measure X) at h₂
    rw [atMeasure,← integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (h₁.const_mul s) h₂
  have hj : Integrable (fun p => exp (s*atMeasure G p)) D := by
    refine h.mono' (measurable_const.mul (measurable_atMeasure hm)).exp.aestronglyMeasurable ?_
    filter_upwards [hle] with p hp
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hp
  exact ⟨hj,(integral_mono_ae hj h hle).trans_eq (predictive_integral D hs)⟩

theorem prior_exp (h : IsDirichletProcess α D) (ht : EnvelopeTail α G C c)
    (hm : Measurable G) (hp : ∀ x, 0 ≤ G x) {s : ℝ} (hs : 0 < s) :
    Integrable (fun p => exp (s*atMeasure G p)) D ∧
    (∫ p, exp (s*atMeasure G p) ∂D) ≤ (C/α.real univ) * exp (c*s^2) := by
  obtain ⟨hi,hu⟩ := ht s hs
  obtain ⟨hj,he⟩ := predictive_exp (dp_integrable h (ht.integrable hm hp)) hm
    (dp_integrable h hi)
  have hm' : sampleOnce X ∘ₘ D = (α univ)⁻¹ • α := by
    ext t ht'
    rw [h.measure_bind_sampleOnce_eq ht',smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  rw [hm',integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← div_eq_inv_mul] at he
  exact ⟨hj,he.trans ((div_le_div_of_nonneg_right hu (by positivity)).trans_eq
    (by rw [div_mul_eq_mul_div,measureReal_def]))⟩

end NonparametricBayes.LaplaceTransform

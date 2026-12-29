/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.DominatedMinimax
public import NonparametricBayes.Testing.Cover

/-! # From a weighted risk to separate error bounds
GV (2017), Corollary D.7 and Proposition D.8, pp. 539–540.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] {P : Measure X}

theorem test_expectation_eq {φ : X → ℝ} [IsFiniteMeasure P]
    (hm : Measurable φ) (hu : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂P) = ENNReal.ofReal (∫ x, φ x ∂P) := by
  have hi : Integrable φ P := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hu x).1]; exact (hu x).2)
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hu x).1)).symm

theorem testable_of_weighted [IsFiniteMeasure P] {K : Θ → Measure X} {A : Set Θ}
    {S : Set (Measure X)} (hf : ∀ θ ∈ A, IsFiniteMeasure (K θ)) (hk : ∀ θ ∈ A, K θ ∈ S)
    {c D : ℝ} (hc : 0 < c) (h : c*D ∈ attainableRisks P S 1 (c^2)) :
    Testable P K A (ENNReal.ofReal (c*D)) (ENNReal.ofReal (c⁻¹*D)) := by
  rcases A.eq_empty_or_nonempty with he|⟨θ₀,hθ₀⟩
  · exact ⟨fun _ => 0,measurable_const,fun _ => zero_le,by simp,by simp [he]⟩
  obtain ⟨φ,hm,hu,ht⟩ := h
  have h1 := ht _ (hk θ₀ hθ₀)
  have hn : 0 ≤ (∫ x, 1-φ x ∂K θ₀) := integral_nonneg fun x => (test_complement_mem_Icc hu x).1
  have hp : 0 ≤ (∫ x, φ x ∂P) := integral_nonneg fun x => (hu x).1
  refine ⟨fun x => ENNReal.ofReal (φ x),hm.ennreal_ofReal,fun x => ?_,?_,?_⟩
  · exact (ENNReal.ofReal_le_ofReal (hu x).2).trans_eq ENNReal.ofReal_one
  · rw [test_expectation_eq hm hu]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg (sq_nonneg c) hn])
  intro θ hθ
  have := hf θ hθ
  have he (x) : 1 - ENNReal.ofReal (φ x) = ENNReal.ofReal (1-φ x) := by
    rw [ENNReal.ofReal_sub _ (hu x).1, ENNReal.ofReal_one]
  simp_rw [he]
  rw [test_expectation_eq (φ := fun x => 1-φ x) (measurable_const.sub hm)
      (test_complement_mem_Icc hu)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul,le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ hc
  linarith [ht _ (hk θ hθ)]

end NonparametricBayes

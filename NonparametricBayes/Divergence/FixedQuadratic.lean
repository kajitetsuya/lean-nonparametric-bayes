/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogWitness
public import NonparametricBayes.Divergence.Quadratic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Fixed-truth family criterion and a common measurable radius
Kaji (2026), Theorem 2, and GV (2017), equations (8.3) and (8.8),
pp. 197 and 199. The family criterion uses separate constants for KL
and centered variation. The radius transfer is a strict inclusion.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem fixed_quadratic_iff (P : Measure X) [IsProbabilityMeasure P]
    (F : Set (ProbabilityMeasure X)) {c : ℝ} (hc : 1 < c) :
    (∃ a b : ℝ≥0∞, a ≠ ∞ ∧ b ≠ ∞ ∧ ∀ q : ProbabilityMeasure X, q ∈ F → kl P (q : Measure X) ≤ a * hellingerSq P q ∧
      ∃ h : FiniteKL P q, centeredLogMoment P q 2 h ≤ b * hellingerSq P q) ↔
    (∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ q : ProbabilityMeasure X, q ∈ F → tailLogMoment P (q : Measure X) c 2 ≤ M * hellingerSq P q) := by
  let f := fun i : ↥F => (i.val : Measure X)
  have hp (i) : IsProbabilityMeasure (f i) := i.val.property
  have he := jointQuadratic_iff (Ω := fun _ : ↥F => X) (fun _ => P) f hc
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have hh (i : ↥F) : kl P (f i) ≤ max a b * hellingerSq P (f i) ∧
        ∃ hf : FiniteKL P (f i),
          centeredLogMoment P (f i) 2 hf ≤ max a b * hellingerSq P (f i) := by
      obtain ⟨h₁,hf,h₂⟩ := h i.val i.property
      exact ⟨h₁.trans (mul_le_mul' (le_max_left _ _) le_rfl),hf,
        h₂.trans (mul_le_mul' (le_max_right _ _) le_rfl)⟩
    obtain ⟨M,hM,ht⟩ := he.mp ⟨max a b,by finiteness,hh⟩
    exact ⟨M,hM,fun q hq => ht ⟨q,hq⟩⟩
  · rintro ⟨M,hM,ht⟩
    obtain ⟨C,hC,h⟩ := he.mpr ⟨M,hM,fun i => ht i.val i.property⟩
    exact ⟨C,C,hC,hC,fun q hq => h ⟨q,hq⟩⟩

noncomputable def quadraticCost (c : ℝ) (M : ℝ≥0∞) :=
  max (ENNReal.ofReal (klUpperCoeff c) + ENNReal.ofReal (Real.log c)⁻¹ * M)
    (ENNReal.ofReal (variationUpperCoeff c 2) + M)

theorem inPriorBall_strict_quadratic_transfer {c ε : ℝ} (hc : 1 < c) (he : 0 < ε)
    {M : ℝ≥0∞} (hm : M ≠ ∞)
    (ht : tailLogMoment P Q c 2 ≤ M * hellingerSq P Q)
    (hh : hellingerSq P Q < ENNReal.ofReal (ε^2) / quadraticCost c M) :
    InPriorBall P Q 2 ε := by
  have hpos : 0 < quadraticCost c M := lt_of_lt_of_le
    (ENNReal.ofReal_pos.mpr (klUpperCoeff_pos c)) (le_self_add.trans (le_max_left _ _))
  have hfin : quadraticCost c M ≠ ∞ := by unfold quadraticCost; finiteness
  have h := (ENNReal.lt_div_iff_mul_lt (.inl hpos.ne') (.inl hfin)).mp hh
  rw [mul_comm] at h
  rw [inPriorBall_two_iff_inKLRegion_ofReal_sq he]
  apply inKLRegion_of_tail hc le_rfl ht
  · rw [← mul_assoc, ← add_mul]
    exact lt_of_le_of_lt (mul_le_mul' (le_max_left _ _) le_rfl) h
  · rw [← add_mul]
    exact lt_of_le_of_lt (mul_le_mul' (le_max_right _ _) le_rfl) h

theorem exists_prior_witness_of_strict_ball {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {c ε : ℝ} (hc : 1 < c) (he : 0 < ε) {M m : ℝ≥0∞} (hm : M ≠ ∞)
    {W : Set Θ} (hW : MeasurableSet W) (hw : m ≤ π W)
    (ht : ∀ θ ∈ W, tailLogMoment P (q θ) c 2 ≤ M * hellingerSq P (q θ))
    (hh : ∀ θ ∈ W, hellingerSq P (q θ) < ENNReal.ofReal (ε^2) / quadraticCost c M) :
    ∃ B : Set Θ, MeasurableSet B ∧ m ≤ π B ∧ ∀ θ ∈ B, InPriorBall P (q θ) 2 ε :=
  ⟨W,hW,hw,fun θ hθ => inPriorBall_strict_quadratic_transfer hc he hm (ht θ hθ) (hh θ hθ)⟩

end NonparametricBayes

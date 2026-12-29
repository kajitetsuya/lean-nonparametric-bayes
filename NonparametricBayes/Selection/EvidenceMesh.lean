/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.EnvelopeBudget

/-! # Uniform marginal likelihood control
Rousseau and Szabó, arXiv:1504.04814v3, PDF pp. 7–10,
Theorem 2.1 and Corollary 2.1. Control each member of a
possibly uncountable family by one tested envelope from a finite
collection. All events are bounded in outer probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ Λ : Type*} [MeasurableSpace X] {P : Measure X}
    {m : Λ → X → ℝ≥0∞} {D : Set Λ} {t : ℝ}

/-- The marginal likelihoods over `D` are bounded by at most `exp (t / 4)` envelopes, each of
which is controlled by a test. -/
def EvidenceMesh (P : Measure X) (m : Λ → X → ℝ≥0∞) (D : Set Λ) (t : ℝ) :=
  ∃ (k : ℕ) (U : Fin k → X → ℝ≥0∞), (k:ℝ) ≤ exp (t/4) ∧
    (∀ i, TestedEvidence P (U i) (2*layerDecay t) (3*layerDecay t)) ∧
    ∀ a ∈ D, ∃ i, ∀ x, m a x ≤ U i x

theorem layerDecay_positive (t : ℝ) : 0 < layerDecay t :=
  ENNReal.ofReal_pos.mpr (exp_pos _)

theorem layerDecay_add (s t : ℝ) :
    layerDecay (s+t) = layerDecay s * layerDecay t := by
  rw [layerDecay,layerDecay,layerDecay,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem two_mul_layerDecay_le_layerDecay {k : ℕ} (ht : 0 ≤ t) (hk : (k:ℝ) ≤ exp (t/4)) :
    k*(2*layerDecay t+3*layerDecay t/layerDecay (t/4)) ≤ 5*layerDecay (t/2) := by
  have he : layerDecay t/layerDecay (t/4) = layerDecay (3*t/4) := by
    rw [layerDecay,layerDecay,layerDecay,← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
    congr 2
    ring
  rw [mul_div_assoc,he]
  have hh : (k:ℝ≥0∞)*layerDecay (3*t/4) ≤ layerDecay (t/2) := by
    rw [← ENNReal.ofReal_natCast,layerDecay,layerDecay,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,show t/4 + -(3*t/4) = -(t/2) by ring]
  refine le_trans (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl (transport_decay_mono (by linarith : 3*t/4 ≤ t))) le_rfl)) ?_
  rw [show 2*layerDecay (3*t/4) + 3*layerDecay (3*t/4) = 5*layerDecay (3*t/4) by ring,
    mul_left_comm]
  exact mul_le_mul' le_rfl hh

theorem EvidenceMesh.measure_setOf_exists_le_layerDecay (h : EvidenceMesh P m D t) (ht : 0 ≤ t) :
    P {x | ∃ a ∈ D, layerDecay (t/4) ≤ m a x} ≤ 5*layerDecay (t/2) := by
  obtain ⟨k,U,hk,hu,hc⟩ := h
  let A := fun i => {x | layerDecay (t/4) ≤ U i x}
  refine le_trans (b := P (⋃ i, A i)) (measure_mono ?_) ?_
  · rintro x ⟨a,ha,he⟩
    obtain ⟨i,hi⟩ := hc a ha
    exact mem_iUnion.mpr ⟨i,he.trans (hi x)⟩
  refine (measure_iUnion_fintype_le P A).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (hu i).tail_le (layerDecay_positive (t/4)).ne' ENNReal.ofReal_ne_top
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (two_mul_layerDecay_le_layerDecay ht hk)

theorem EvidenceMesh.locate_le (h : EvidenceMesh P m D t) (ht : 0 ≤ t)
    {best : X → Λ} {anchor : X → ℝ≥0∞}
    (hb : ∀ x, layerDecay (t/4) ≤ anchor x → layerDecay (t/4) ≤ m (best x) x) :
    P {x | best x ∈ D} ≤ P {x | anchor x < layerDecay (t/4)} + 5*layerDecay (t/2) := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add le_rfl (h.measure_setOf_exists_le_layerDecay ht)))
  intro x hx
  rcases lt_or_ge (anchor x) (layerDecay (t/4)) with h₁|h₁
  · exact Or.inl h₁
  exact Or.inr ⟨best x,hx,hb x h₁⟩

theorem EvidenceMesh.posterior_tail_le (h : EvidenceMesh P m D t) (ht : 0 ≤ t)
    {best : X → Λ} {Z q : X → ℝ≥0∞}
    (hq : ∀ x, best x ∈ D → Z x*q x ≤ m (best x) x) :
    P {x | layerDecay (t/8) ≤ q x} ≤
      P {x | best x ∉ D} + P {x | Z x < layerDecay (t/8)} + 5*layerDecay (t/2) := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (h.measure_setOf_exists_le_layerDecay ht)))
  intro x hx
  by_cases hd : best x ∈ D
  · rcases lt_or_ge (Z x) (layerDecay (t/8)) with h₁|h₁
    · exact Or.inl (Or.inr h₁)
    refine Or.inr ⟨best x,hd,?_⟩
    rw [show t/4 = t/8+t/8 by ring,layerDecay_add]
    exact (mul_le_mul' h₁ hx).trans (hq x hd)
  exact Or.inl (Or.inl hd)

end NonparametricBayes

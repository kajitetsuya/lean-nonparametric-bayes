/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LayerContraction
public import NonparametricBayes.Contraction.RemainingMass

/-! # Lower contraction rates and posterior annuli
GV (2017), Definition 8.34 and Theorem 8.35, pp. 218–219. No
symmetry or metric structure is needed. The loss, sampling space,
parameter space, and prior may all depend on the index.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {I : Type*} {L : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]

/-- Every vanishing multiplier, including one that is identically zero.
The positive-part convention only enlarges the ball at negative multipliers. -/
def LowerRate (L : Filter I) (P : ∀ i, Measure (X i)) (R : ∀ i, Kernel (X i) (Θ i))
    (loss : ∀ i, Θ i → ℝ≥0∞) (d : I → ℝ≥0∞) : Prop :=
  ∀ m : I → ℝ, Tendsto m L (𝓝 0) →
    Rejects L P R (fun i => {θ | loss i θ ≤ ENNReal.ofReal (m i) * d i})

variable {P : ∀ i, Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)}
    {loss : ∀ i, Θ i → ℝ≥0∞} {d r : I → ℝ≥0∞}

theorem lowerRate_of_fixed (h : Rejects L P R (fun i => {θ | loss i θ ≤ d i})) :
    LowerRate L P R loss d := by
  intro m hm
  apply h.mono
  filter_upwards [hm.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have hh : ENNReal.ofReal (m i) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal hi.le).trans_eq ENNReal.ofReal_one
  exact fun _ hx => le_trans hx ((mul_le_mul' hh le_rfl).trans_eq (one_mul _))

theorem LowerRate.mono (h : LowerRate L P R loss d) {C : ℝ} (hc : 0 ≤ C)
    (hr : ∀ᶠ i in L, r i ≤ ENNReal.ofReal C * d i) :
    LowerRate L P R loss r := by
  intro m hm
  refine (h (fun i => C*m i) (by simpa using hm.const_mul C)).mono ?_
  filter_upwards [hr] with i hi
  intro θ hθ
  refine le_trans hθ ((mul_le_mul' le_rfl hi).trans_eq ?_)
  rw [ENNReal.ofReal_mul hc,mul_left_comm,mul_assoc]

theorem LowerRate.rejects_compl_setOf_and_lt (hl : LowerRate L P R loss d)
    (hu : Contracts L P R loss r)
    {m M : I → ℝ} (hm : Tendsto m L (𝓝 0)) (hM : Tendsto M L atTop) :
    Rejects L P R (fun i =>
      {θ | ENNReal.ofReal (m i)*d i < loss i θ ∧ loss i θ < ENNReal.ofReal (M i)*r i}ᶜ) := by
  refine ((hl m hm).union (hu M hM)).mono (Eventually.of_forall ?_)
  intro i θ hθ
  simp only [mem_compl_iff,mem_ofPred_eq,not_and,not_lt] at hθ
  rcases le_or_gt (loss i θ) (ENNReal.ofReal (m i)*d i) with h|h
  · exact Or.inl h
  exact Or.inr (hθ h)

variable [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsMarkovKernel (R i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {δ : I → ℝ≥0∞} {t : I → ℝ} {W : ∀ i, Set (Θ i)}

/-- (8.44) with varying moment orders, arbitrary nonnegative joint
information, and an arbitrary measurable sub-witness. -/
theorem lowerRate_of_moment_ratio (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ L (𝓝 0)) {k : I → ℝ}
    (h : ∀ᶠ i in L, 0 ≤ t i ∧ 1 ≤ k i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) (k i) hf ≤ ENNReal.ofReal ((Real.sqrt (t i)) ^ k i)) ∧
      π i {θ | loss i θ ≤ d i} ≤ ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i) * δ i) :
    LowerRate L P R loss d :=
  lowerRate_of_fixed (rejects_of_moment_ratio hR hδ h)

theorem lowerRate_of_kl_ratio (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ L (𝓝 0)) {D : I → ℝ} (hd : Tendsto D L atTop)
    (h : ∀ᶠ i in L, 0 ≤ t i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ t i) ∧
      π i {θ | loss i θ ≤ d i} ≤ ENNReal.ofReal (Real.exp (-(D i*t i))) * π i (W i) * δ i) :
    LowerRate L P R loss d :=
  lowerRate_of_fixed (rejects_of_kl_ratio hR hδ hd h)

end NonparametricBayes

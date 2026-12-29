/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogRegion

/-! # Measurable Hellinger witnesses at higher orders
GV (2017), (8.3), p. 197, with the Kaji (2026) tail condition.
The prior need only charge a measurable subset where the inequalities
are uniform. No measurability of the whole parameter region is required.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P]

theorem exists_logWitness (π : Measure Θ) (q : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (q θ)]
    {W : Set Θ} {k c : ℝ} (hk : 2 ≤ k) (hc : 1 < c)
    {r t u v m : ℝ≥0∞} (hW : MeasurableSet W) (hm : m ≤ π W)
    (hh : ∀ θ ∈ W, hellingerSq P (q θ) ≤ r)
    (ht : ∀ θ ∈ W, tailLogMoment P (q θ) c k ≤ t)
    (hu : ENNReal.ofReal (klUpperCoeff c) * r +
      ENNReal.ofReal ((Real.log c)^(k-1))⁻¹ * t < u)
    (hv : ENNReal.ofReal ((2:ℝ)^k) *
      (ENNReal.ofReal (variationUpperCoeff c k) * r + t) < v) :
    ∃ A : Set Θ, MeasurableSet A ∧ m ≤ π A ∧ ∀ θ ∈ A, InLogRegion P (q θ) k u v :=
  ⟨W,hW,hm,fun _ hθ => inLogRegion_of_tail hc hk (hh _ hθ) (ht _ hθ) hu hv⟩

/-- A general order formulation of (8.3) with a single positive radius.
Order zero means a KL constraint alone. -/
def InPriorBall (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (k ε : ℝ) : Prop :=
  0 < ε ∧ ((k = 0 ∧ kl P Q < ENNReal.ofReal (ε^2)) ∨
    (0 < k ∧ InLogRegion P Q k (ENNReal.ofReal (ε^2)) (ENNReal.ofReal (ε^k))))

variable {Q : Measure X} [IsProbabilityMeasure Q] {ε : ℝ}

theorem inPriorBall_zero_iff_kl_lt_ofReal_sq (he : 0 < ε) :
    InPriorBall P Q 0 ε ↔ kl P Q < ENNReal.ofReal (ε^2) := by
  simp [InPriorBall,he]

theorem inPriorBall_two_iff_inKLRegion_ofReal_sq (he : 0 < ε) :
    InPriorBall P Q 2 ε ↔ InKLRegion P Q (ENNReal.ofReal (ε^2)) (ENNReal.ofReal (ε^2)) := by
  norm_num [InPriorBall,he,Real.rpow_two,inLogRegion_two_iff_inKLRegion]

theorem InPriorBall.finiteKL_finite {k : ℝ} (h : InPriorBall P Q k ε) : FiniteKL P Q := by
  rcases h.2 with h|h
  · exact h.2.trans_le le_top
  exact h.2.1.trans_le le_top

end NonparametricBayes

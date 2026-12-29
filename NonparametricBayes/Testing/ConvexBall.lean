/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ConvexTests

/-! # Local tests in a semimetric with convex balls
GV (2017), Proposition D.8, p. 540. The triangle and comparison
inequalities are needed only at the indicated centers. The ball
can be taken relative to a model of dominated laws.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {μ P : Measure X}
    [SigmaFinite μ] [IsProbabilityMeasure P]

theorem testable_convex_ball_test (n : ℕ) (hp : P ≪ μ)
    {F : Set (Measure X)} (hf : ∀ R ∈ F, IsProbabilityMeasure R) (hq : ∀ R ∈ F, R ≪ μ)
    (d : Measure X → Measure X → ℝ) (Q : Measure X) {ε c : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hsep : ε ≤ d P Q)
    (htri : ∀ R ∈ F, d P Q ≤ d P R + d R Q)
    (hdom : ∀ R ∈ F, d P R ≤ √(hellingerSq P R).toReal)
    (hconv : Convex ℝ≥0 {R ∈ F | d R Q < ε/2}) :
    Testable (Measure.pi fun _ : Fin n => P) (fun R => Measure.pi fun _ : Fin n => R)
      {R ∈ F | d R Q < ε/2} (ENNReal.ofReal (c * exp (-(n*ε^2)/8)))
      (ENNReal.ofReal (c⁻¹ * exp (-(n*ε^2)/8))) := by
  let S := {R ∈ F | d R Q < ε/2}
  have hd : ∀ R ∈ S, (ε/2)^2 ≤ (hellingerSq P R).toReal := by
    rintro R ⟨hR,hr⟩
    have h : ε/2 ≤ √(hellingerSq P R).toReal := by
      linarith [htri R hR,hdom R hR]
    exact (Real.le_sqrt (half_pos he).le ENNReal.toReal_nonneg).mp h
  rw [show -(n*ε^2)/8 = -((n:ℝ)*(ε/2)^2)/2 by ring]
  exact testable_convex_repeated_test n hp hconv (fun R hR => hf R hR.1)
    (fun R hR => hq R hR.1) hd
    (fun R hR => ⟨fun _ => R,fun _ => hR,rfl⟩) hc

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SemiparametricLimit

/-! # Local assumptions under arbitrary arrays of sampling laws
GV (2017), Theorems 12.8–9, pp. 371–376. The bad sets need not be measurable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {E F : ∀ j, Ω j → Prop}

/-- Probability of failure tends to zero in outer measure. -/
def Reliable (l : Filter J) (μ : ∀ j, Measure (Ω j)) (E : ∀ j, Ω j → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, (μ j).real {x | ¬ E j x} ≤ ε

theorem event_and_le {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsFiniteMeasure P]
    (A B : Y → Prop) :
    P.real {x | ¬(A x ∧ B x)} ≤ P.real {x | ¬A x} + P.real {x | ¬B x} :=
  (measureReal_mono (show {x | ¬(A x ∧ B x)} ⊆ {x | ¬A x} ∪ {x | ¬B x} by
    intro x hx;exact not_and_or.mp hx)).trans (measureReal_union_le _ _)

theorem Reliable.and (h : Reliable l μ E) (g : Reliable l μ F) :
    Reliable l μ (fun j x => E j x ∧ F j x) := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with j hj hk
  exact (event_and_le (μ j) (E j) (F j)).trans (by linarith)

omit [∀ j, IsProbabilityMeasure (μ j)] in
theorem Reliable.of_ae (h : ∀ᶠ j in l, ∀ᵐ x ∂μ j, E j x) : Reliable l μ E := by
  intro ε he
  filter_upwards [h] with j hj
  rw [measureReal_def,ae_iff.mp hj,ENNReal.toReal_zero]
  exact he.le

theorem Reliable.mono (h : Reliable l μ E) (hf : ∀ᶠ j in l, ∀ x, E j x → F j x) :
    Reliable l μ F := by
  intro ε he
  filter_upwards [h ε he,hf] with j hj hk
  refine (measureReal_mono ?_).trans hj
  exact fun x hx hy => hx (hk x hy)

theorem Reliable.add_tight {ε : ℝ} (h : Reliable l μ E) (he : 0 < ε)
    (ht : ∀ᶠ j in l, (μ j).real {x | ¬ F j x} ≤ ε/2) :
    ∀ᶠ j in l, (μ j).real {x | ¬(E j x ∧ F j x)} ≤ ε := by
  filter_upwards [h _ (half_pos he),ht] with j hj hk
  exact (event_and_le (μ j) (E j) (F j)).trans (by linarith)

end NonparametricBayes.LocalAsymptoticNormality

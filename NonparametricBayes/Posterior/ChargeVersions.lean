/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.ChargeReal

/-! # Measurable representatives of random charges
GV (2017), Theorem 3.1, pp. 27–28. The sample space need not be
complete. Coordinates can be given only up to almost sure equality.
-/
@[expose] public section
open MeasureTheory Set Filter
namespace NonparametricBayes
variable {X Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
    {π : Measure Ω} [IsProbabilityMeasure π] {μ : Measure X} [IsFiniteMeasure μ]
    {Z : Set X → Ω → ℝ}

/-- Every coordinate may have its own exceptional set. A full-mass
coordinate is enough to exclude the empty target space. -/
theorem exists_randomMeasure_version
    (hm : ∀ s, MeasurableSet s → AEMeasurable (Z s) π)
    (hn : ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, 0 ≤ Z s ω)
    (hu : ∀ᵐ ω ∂π, Z univ ω = 1)
    (ha : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
      ∀ᵐ ω ∂π, Z (s ∪ t) ω = Z s ω + Z t ω)
    (he : ∀ s, MeasurableSet s → (∫ ω, Z s ω ∂π) = μ.real s) :
    ∃ F : Ω → ProbabilityMeasure X, Measurable F ∧
      ∀ s, MeasurableSet s → ∀ᵐ ω ∂π, Z s ω = (F ω : Measure X).real s := by
  classical
  let Y := fun s => if h : MeasurableSet s then (hm s h).mk (Z s) else fun _ => 0
  have hY (s : Set X) (hs : MeasurableSet s) : Z s =ᵐ[π] Y s := by
    simp only [Y,dite_eq_left hs]
    exact (hm s hs).ae_eq_mk
  have hh : IsRandomCharge π Y μ := by
    constructor
    · intro s hs
      simp only [Y,dite_eq_left hs]
      exact (hm s hs).measurable_mk
    · intro s hs
      filter_upwards [hY s hs,hn s hs] with ω hx hy
      rwa [← hx]
    · filter_upwards [hY _ MeasurableSet.univ,hu] with ω hx hy
      exact hx.symm.trans hy
    · intro s t hs ht hd
      filter_upwards [hY s hs,hY t ht,hY _ (hs.union ht),ha s t hs ht hd] with ω h1 h2 h3 h4
      rw [← h1,← h2,← h3,h4]
    · intro s hs
      exact (integral_congr_ae (hY s hs).symm).trans (he s hs)
  have : Nonempty X := by
    by_contra! hempty
    have h0 := hh.empty
    have heq : (univ : Set X) = ∅ := by ext x; exact isEmptyElim x
    rw [← heq] at h0
    obtain ⟨ω,h1,h2⟩ := (h0.and hh.full).exists
    exact zero_ne_one (h1.symm.trans h2)
  obtain ⟨F,hF,hf⟩ := hh.exists_version
  exact ⟨F,hF,fun s hs => (hY s hs).trans (hf s hs)⟩

end NonparametricBayes

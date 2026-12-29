/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.EmpiricalMax
import NonparametricBayes.DirichletLimit.KieferCoupling
import NonparametricBayes.DirichletLimit.IidKiefer

/-! # Strong approximation for the canonical posterior cdf
GV (2017), Theorem 12.5, pp. 366–367. Use a sequence of posterior
draws with updated mass a+n, allowing an arbitrary real sampling law.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NonparametricBayes.DirichletDonsker
open KieferCoupling

theorem strong_kiefer (α : Measure ℝ) [IsFiniteMeasure α] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) (_ : IsProbabilityMeasure Q),
      CouplingLaw α Q K F ∧ ∀ P : Measure ℝ, ∀ _ : IsProbabilityMeasure P,
        CommonStrong α P Q K F := by
  obtain ⟨Ω,m,Q,K,F,hQ,h,h₁⟩ := posterior_kiefer α
  refine ⟨Ω,m,Q,K,F,hQ,h₁,fun P hP => ?_⟩
  obtain ⟨C,hC,he⟩ := CdfMax.exists_ae_eventually_abs_empiricalCdf_le_frequency P
  exact h.commonStrong_iid hC.le he

end NonparametricBayes.DirichletDonsker

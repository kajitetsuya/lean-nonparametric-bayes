/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.Kiefer
import NonparametricBayes.DirichletLimit.KieferRates

/-! # Simultaneous conditional couplings for the Dirichlet process
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229.
The auxiliary probability space is independent of any choice of data.
Each inequality even controls an exceptional set shared by all data rows.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NonparametricBayes.DirichletDonsker
open KieferCoupling

theorem posterior_kiefer (α : Measure ℝ) [IsFiniteMeasure α] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω),
      IsProbabilityMeasure P ∧ Approximates α P K F ∧ CouplingLaw α P K F := by
  obtain ⟨Ω,m,P,K,hP,hK⟩ := exists_continuousKiefer
  obtain ⟨Ω',m',Q,W,F,hQ,h⟩ := exists_posterior_simulation hK α
  exact ⟨Ω',m',Q,W,F,hQ,h,h.coupling_law⟩

end NonparametricBayes.DirichletDonsker

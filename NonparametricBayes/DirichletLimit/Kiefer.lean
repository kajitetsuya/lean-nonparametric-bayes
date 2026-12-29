/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.KieferLaw
import EmpiricalProcess.Probability.BrownianBridgeExists

/-! # One continuous Kiefer process for every row
Ray and van der Vaart, EJS 15 (2021), Theorem 3, pp. 2228–2229.
Unpin a completely tied-down sheet by a deterministic change of time.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Real
open scoped NNReal
namespace NonparametricBayes.DirichletDonsker
open KieferCoupling

theorem exists_continuousKiefer :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (K : UnitTime × ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ ContinuousKiefer P K := by
  obtain ⟨Ω, _, P, W, hP, hm, hc, he, hg, h₀, hv⟩ := exists_completelyTuckedBrownianSheet
  let φ := fun p : UnitTime × ℝ≥0 => (p.1,clock p.2)
  let K := fun p : UnitTime × ℝ≥0 => fun ω => (1+(p.2:ℝ))*W (φ p) ω
  have hφ : Continuous φ := continuous_fst.prodMk (clock_continuous.comp continuous_snd)
  refine ⟨Ω,inferInstance,P,K,hP,fun p => (hm _).const_mul _,fun ω => ?_,fun ω t => ?_,
    fun ω s => ?_,?_,fun p => ?_,fun p q => ?_⟩
  · exact (continuous_const.add (NNReal.continuous_coe.comp continuous_snd)).mul ((hc ω).comp hφ)
  · simp only [K,φ,(he ω (clock t)).1,(he ω (clock t)).2.2.1,mul_zero,and_self]
  · have hz : clock 0 = 0 := by ext;simp [clock]
    simp only [K,φ,hz,(he ω s).2.1,mul_zero]
  · exact (hg.comp_right φ).smul (fun p => 1+(p.2:ℝ))
  · unfold K
    rw [integral_const_mul,h₀,mul_zero]
  unfold K
  rw [covariance_const_mul_left,covariance_const_mul_right,hv]
  change (1+(p.2:ℝ))*((1+(q.2:ℝ))*(KieferCoupling.kernel p.1 q.1 *
    KieferCoupling.kernel (clock p.2) (clock q.2))) = _
  rw [← clock_covariance_eq p.2 q.2]
  ring

end NonparametricBayes.DirichletDonsker

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Moments.Variance

/-! # From a single tail bound and bounded variance to a small mean
GV (2017), Theorem 12.2, pp. 364–365, A quantitative uniform integrability criterion without a raw measurability assumption on the original statistic.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {r v t : ℝ}

theorem mean_one_tail_le (hm : Measurable f) (hi : MemLp f 2 P)
    (hn : ∀ ω, 0 ≤ f ω) (hr : 0 ≤ r) (ht : 0 < t) :
    (∫ ω, f ω ∂P) ≤ r + t*variance f P +
      ((∫ ω, f ω ∂P)+t⁻¹)*P.real {ω | r < f ω} := by
  let m := ∫ ω, f ω ∂P
  let A := {ω | r < f ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  have h₀ : 0 ≤ m := integral_nonneg hn
  have he (x : ℝ) : x ≤ t*x^2+t⁻¹ := by
    field_simp
    nlinarith [sq_nonneg (t*x-1/2)]
  let g := fun ω => (f ω-m)^2
  have hg : Integrable g P := (hi.sub (memLp_const m)).integrable_sq
  let b := A.indicator (fun _ => m+t⁻¹)
  have hb : Integrable b P := (integrable_const _).indicator hA
  have hu (ω : Ω) : f ω ≤ r+t*g ω+b ω := by
    by_cases h : ω ∈ A
    · rw [show b ω = m+t⁻¹ from indicator_of_mem h _]
      unfold g
      linarith [he (f ω-m)]
    rw [show b ω = 0 from indicator_of_notMem h _]
    exact (le_of_not_gt h).trans (by unfold g;linarith [mul_nonneg ht.le (sq_nonneg (f ω-m))])
  have hj := integral_mono (hi.integrable (by norm_num))
    (((integrable_const r).add (hg.const_mul t)).add hb) hu
  simp only [Pi.add_apply] at hj
  refine hj.trans_eq ?_
  rw [integral_add (show Integrable (fun x => r+t*g x) P from (integrable_const r).add (hg.const_mul t)) hb,
    integral_add (integrable_const r) (hg.const_mul t),integral_const,probReal_univ,one_smul,
    integral_const_mul,variance_eq_integral hm.aemeasurable,show (∫ ω, b ω ∂P) =
      (m+t⁻¹)*P.real A by
        unfold b
        rw [integral_indicator hA, setIntegral_const,smul_eq_mul,mul_comm]]

theorem mean_small_le {ε m p : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hp₁ : p ≤ 1/2) (hp₂ : p ≤ ε*(ε/(8*(v+1)))/8)
    (h : m ≤ ε/8 + ε/(8*(v+1))*v + (m+(ε/(8*(v+1)))⁻¹)*p) :
    m ≤ ε := by
  let t := ε/(8*(v+1))
  have ht : 0 < t := by unfold t;positivity
  have he : t*(v+1) = ε/8 := by unfold t;field_simp
  have hl : t⁻¹*p ≤ ε/8 := by
    rw [inv_mul_le_iff₀ ht]
    exact hp₂.trans_eq (by ring)
  change m ≤ ε/8+t*v+(m+t⁻¹)*p at h
  nlinarith [mul_le_mul_of_nonneg_left hp₁ hm]

end NonparametricBayes.OuterTest

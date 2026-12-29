/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Uniform stochastic control of a differentiable path
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. A single anchor and the integrated derivative bound the entire path. The result uses only first absolute moments.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ} {F D : ℝ → Ω → ℝ}

def pathCost (F D : ℝ → Ω → ℝ) (A : ℝ) (z : Ω) :=
  ‖F 0 z‖ₑ + ∫⁻ t in Ioc (0:ℝ) A, ‖D t z‖ₑ

theorem path_measurable (hm : Measurable (F 0)) (hd : Measurable (Function.uncurry D)) (A : ℝ) :
    Measurable (pathCost F D A) :=
  hm.eNorm.add hd.eNorm.lintegral_prod_left'

omit [MeasurableSpace Ω] in
theorem eNorm_le_pathCost (h : ∀ t ∈ Icc (0:ℝ) A, ∀ z, HasDerivAt (fun u => F u z) (D t z) t)
    (hc : ∀ z, ContinuousOn (fun u => D u z) (Icc (0:ℝ) A))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) A) (z : Ω) :
    ‖F x z‖ₑ ≤ pathCost F D A z := by
  have hs : Set.uIcc 0 x ⊆ Icc 0 A := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => F u z) (f' := fun u => D u z)
    (fun t ht => h t (hs ht) z) (((hc z).mono hs).intervalIntegrable)
  rw [intervalIntegral.integral_of_le hx.1] at hi
  have he := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioc 0 x))
    (fun t => D t z)
  rw [hi] at he
  refine le_trans (b := ‖F 0 z + (F x z-F 0 z)‖ₑ) (by rw [add_sub_cancel]) ?_
  exact (eNorm_add_le _ _).trans (add_le_add le_rfl
    (he.trans (lintegral_mono_set (Ioc_subset_Ioc_right hx.2))))

theorem lintegral_pathCost_le_add_ofReal (hm : Measurable (F 0))
    (hd : Measurable (Function.uncurry D))
    {u v : ℝ≥0∞} (hu : (∫⁻ z, ‖F 0 z‖ₑ ∂P) ≤ u)
    (hv : ∀ t ∈ Icc (0:ℝ) A, (∫⁻ z, ‖D t z‖ₑ ∂P) ≤ v) :
    (∫⁻ z, pathCost F D A z ∂P) ≤ u + v * ENNReal.ofReal A := by
  unfold pathCost
  rw [lintegral_add_left hm.eNorm,← lintegral_lintegral_swap (f := fun t z => ‖D t z‖ₑ) hd.eNorm.aemeasurable]
  refine add_le_add hu ((setLIntegral_mono' measurableSet_Ioc fun t ht =>
    hv t (Ioc_subset_Icc_self ht)).trans_eq ?_)
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

end NonparametricBayes.AdaptiveCredibleBall

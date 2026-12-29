/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.HaarPrimitive
public import NonparametricBayes.PolyaTree.WeightedTests

/-! # Uniform tests on integrated Haar series
Castillo (2017), Theorem 2, p. 2079, and (27), p. 2100.
A test on continuous paths pulls back to a multiscale test
after one fixed normalization. Integrability on supported laws
then follows from the coordinate theorem.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped unitInterval Topology
namespace NonparametricBayes

def primitiveConstant := 1 + ∑' j, tentMajorant j

theorem one_le_primitiveConstant : 1 ≤ primitiveConstant :=
  le_add_of_nonneg_right (tsum_nonneg fun j => by unfold tentMajorant; positivity)

theorem primitiveConstant_pos : 0 < primitiveConstant :=
  zero_lt_one.trans_le one_le_primitiveConstant

theorem abs_haarPrimitive_le_primitiveConstant {z u : List Bool → ℝ}
    (hz : WeightedNull primitiveWeight z) (hu : WeightedNull primitiveWeight u)
    {ε : ℝ} (he : 0 < ε) (hb : ∀ l, |z l-u l| ≤ ε*primitiveWeight l) (x : I) :
    |haarPrimitive z x-haarPrimitive u x| ≤ ε*primitiveConstant := by
  have hs : HasSum (fun j => ε * tentMajorant j) (ε * ∑' j, tentMajorant j) :=
    tentMajorant_summable.hasSum.mul_left ε
  rw [haarPrimitive,haarPrimitive,← (hz.tent_summable x).tsum_sub (hu.tent_summable x),
    ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hs ?_).trans ?_
  · intro j
    have hi := norm_tentLevel_le_tentMajorant (z := z-u) hb j x
    rwa [tentLevel_apply,Pi.sub_apply,sub_div,sub_mul,← tentLevel_apply,← tentLevel_apply] at hi
  unfold primitiveConstant
  linarith

def ContinuousTest (T : (I → ℝ) → ℝ) :=
  (∀ f, Continuous f → |T f| ≤ 1) ∧
  ∀ f g, Continuous f → Continuous g → ∀ ε : ℝ, 0 < ε →
    (∀ x, |f x-g x| ≤ ε) → |T f-T g| ≤ ε

theorem ContinuousTest.weightedTest_primitiveWeight {T : (I → ℝ) → ℝ} (h : ContinuousTest T) :
    WeightedTest primitiveWeight (fun z => T (haarPrimitive z) / primitiveConstant) := by
  have hp := primitiveConstant_pos
  constructor
  · intro z hz
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact (h.1 _ hz.continuous_primitive).trans one_le_primitiveConstant
  intro z u hz hu ε he hb
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h.2 _ _ hz.continuous_primitive hu.continuous_primitive _ (mul_pos he hp)
    (abs_haarPrimitive_le_primitiveConstant hz hu he hb)

end NonparametricBayes

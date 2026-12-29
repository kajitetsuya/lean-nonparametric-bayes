/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The Hellinger transform on the common support
GV (2017), Eq. (B.5) and Lemma B.5, pp. 520–521. At endpoints use
the one-sided limits, including at pairs with a vanishing density.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace NonparametricBayes

def geometricKernel (p q t : ℝ) :=
  if 0 < p ∧ 0 < q then exp (t * log p + (1-t) * log q) else 0

theorem geometricKernel_nonneg (p q t : ℝ) : 0 ≤ geometricKernel p q t := by
  unfold geometricKernel
  split <;> positivity

theorem geometricKernel_continuous (p q : ℝ) : Continuous (geometricKernel p q) := by
  unfold geometricKernel
  split <;> fun_prop

theorem convexOn_geometricKernel (p q : ℝ) : ConvexOn ℝ univ (geometricKernel p q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, geometricKernel]
  split
  · have h := convexOn_exp.2 (mem_univ (x * log p + (1-x) * log q))
      (mem_univ (y * log p + (1-y) * log q)) ha hb hab
    simp only [smul_eq_mul] at h
    convert h using 2
    linarith [congrArg (fun r => r * log q) hab]
  simp

theorem geometricKernel_zero {p q : ℝ} (hq : 0 ≤ q) :
    geometricKernel p q 0 = if 0 < p then q else 0 := by
  rcases hq.eq_or_lt with e|h
  · subst q; simp [geometricKernel]
  simp [geometricKernel,h,Real.exp_log h]

theorem geometricKernel_symm (p q t : ℝ) :
    geometricKernel p q t = geometricKernel q p (1-t) := by
  simp only [geometricKernel,and_comm (a := 0 < p),sub_sub_cancel]
  rw [add_comm]

theorem geometricKernel_one {p q : ℝ} (hp : 0 ≤ p) :
    geometricKernel p q 1 = if 0 < q then p else 0 := by
  rw [geometricKernel_symm,sub_self,geometricKernel_zero hp]

theorem geometricKernel_le_chord {p q t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    geometricKernel p q t ≤ t * geometricKernel p q 1 + (1-t) * geometricKernel p q 0 := by
  have h := (convexOn_geometricKernel p q).2 (mem_univ 1) (mem_univ 0)
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simpa [smul_eq_mul] using h

theorem geometricKernel_le {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) : geometricKernel p q t ≤ p + q := by
  refine (geometricKernel_le_chord ht).trans ?_
  rw [geometricKernel_one hp, geometricKernel_zero hq]
  refine add_le_add ((mul_le_mul_of_nonneg_left ?_ ht.1).trans (mul_le_of_le_one_left hp ht.2))
    ((mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)).trans
      (mul_le_of_le_one_left hq (by linarith [ht.1])))
  · split <;> simp [hp]
  · split <;> simp [hq]

theorem geometricKernel_eq {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Ioo (0:ℝ) 1) : geometricKernel p q t = p^t * q^(1-t) := by
  rcases hp.eq_or_lt with e|hp
  · subst p; simp [geometricKernel,Real.zero_rpow ht.1.ne']
  rcases hq.eq_or_lt with e|hq
  · subst q; simp [geometricKernel,Real.zero_rpow (sub_pos.mpr ht.2).ne']
  rw [geometricKernel,ite_eq_left ⟨hp,hq⟩, Real.exp_add,Real.rpow_def_of_pos hp,
    Real.rpow_def_of_pos hq, mul_comm t, mul_comm (1-t)]

theorem geometricKernel_half {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    geometricKernel p q (1/2) = √p * √q := by
  rw [geometricKernel_eq hp hq (by constructor <;> norm_num),
    show (1:ℝ)-1/2=1/2 by norm_num,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]

theorem measurable_geometricKernel {X : Type*} [MeasurableSpace X] {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (t : ℝ) :
    Measurable (fun x => geometricKernel (p x) (q x) t) := by
  unfold geometricKernel
  exact Measurable.ite ((measurableSet_lt measurable_const hp).inter
    (measurableSet_lt measurable_const hq)) (by fun_prop) measurable_const

end NonparametricBayes

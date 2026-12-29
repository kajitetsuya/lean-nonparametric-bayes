/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DyadicCode

/-! # Continuous integration of a dyadic step density
Castillo (2017), Theorem 2, p. 2079. The ramp is the fraction
of a cell below x. The tent is the difference of the two child
ramps. Dyadic boundaries require no exceptional choice.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace NonparametricBayes

def dyadicUnitRamp (x : ℝ) := max 0 (min 1 x)

def dyadicRamp (l : List Bool) (x : I) :=
  dyadicUnitRamp ((x:ℝ)*2^l.length-wordIndex l)

def dyadicTent (l : List Bool) (x : I) :=
  dyadicRamp (false::l) x - dyadicRamp (true::l) x

theorem dyadicUnitRamp_eq_zero {x : ℝ} (h : x ≤ 0) : dyadicUnitRamp x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem dyadicUnitRamp_eq_one {x : ℝ} (h : 1 ≤ x) : dyadicUnitRamp x = 1 := by
  rw [dyadicUnitRamp,min_eq_left h,max_eq_right zero_le_one]

theorem dyadicRamp_mem_Icc_zero (l : List Bool) (x : I) : dyadicRamp l x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_dyadicRamp (l : List Bool) : Continuous (dyadicRamp l) := by
  unfold dyadicRamp dyadicUnitRamp
  fun_prop

theorem continuous_dyadicTent (l : List Bool) : Continuous (dyadicTent l) :=
  (continuous_dyadicRamp _).sub (continuous_dyadicRamp _)

theorem dyadicTent_le (l : List Bool) (x : I) : |dyadicTent l x| ≤ 1 := by
  obtain ⟨a,b⟩ := dyadicRamp_mem_Icc_zero (false::l) x
  obtain ⟨c,d⟩ := dyadicRamp_mem_Icc_zero (true::l) x
  unfold dyadicTent
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem dyadicUnitRamp_add_dyadicUnitRamp_eq (u : ℝ) :
    dyadicUnitRamp (2*u) + dyadicUnitRamp (2*u-1) = 2*dyadicUnitRamp u := by
  rcases le_or_gt u 0 with h|h
  · rw [dyadicUnitRamp_eq_zero h,dyadicUnitRamp_eq_zero (by linarith : 2*u ≤ 0),
      dyadicUnitRamp_eq_zero (by linarith : 2*u-1 ≤ 0)]
    ring
  rcases le_or_gt 1 u with hi|hi
  · rw [dyadicUnitRamp_eq_one hi,dyadicUnitRamp_eq_one (by linarith : 1 ≤ 2*u),
      dyadicUnitRamp_eq_one (by linarith : 1 ≤ 2*u-1)]
    ring
  have hu : dyadicUnitRamp u = u := by rw [dyadicUnitRamp,min_eq_right hi.le,max_eq_right h.le]
  rw [hu]
  rcases le_or_gt (2*u) 1 with he|he
  · rw [dyadicUnitRamp_eq_zero (by linarith : 2*u-1 ≤ 0),dyadicUnitRamp,min_eq_right he,
      max_eq_right (by linarith),add_zero]
  rw [dyadicUnitRamp_eq_one he.le,dyadicUnitRamp,min_eq_right (by linarith),
      max_eq_right (by linarith)]
  ring

theorem dyadicRamp_children (l : List Bool) (x : I) :
    dyadicRamp (false::l) x = dyadicUnitRamp (2*((x:ℝ)*2^l.length-wordIndex l)) ∧
    dyadicRamp (true::l) x = dyadicUnitRamp (2*((x:ℝ)*2^l.length-wordIndex l)-1) := by
  simp only [dyadicRamp,List.length_cons,wordIndex,Bool.toNat_false,Bool.toNat_true,
    pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]
  constructor <;> congr 1 <;> ring

theorem dyadicRamp_add_dyadicRamp_eq (l : List Bool) (x : I) :
    dyadicRamp (false::l) x + dyadicRamp (true::l) x = 2*dyadicRamp l x := by
  rw [(dyadicRamp_children l x).1,(dyadicRamp_children l x).2,dyadicUnitRamp_add_dyadicUnitRamp_eq]
  rfl

theorem dyadicTent_zero {j : ℕ} {l : List Bool} (hl : l ∈ binaryLevel j)
    {x : I} (hne : l ≠ pathNode (dyadicCode x) j) : dyadicTent l x = 0 := by
  have he := mem_binaryLevel_iff_length_eq.mp hl
  have hi : wordIndex l ≠ binIndex x j := by
    rw [← wordIndex_eq_binIndex]
    exact fun h => hne (wordIndex_injective_eq (he.trans (length_pathNode_eq _ _).symm) h)
  rw [dyadicTent,(dyadicRamp_children l x).1,(dyadicRamp_children l x).2,he]
  obtain ⟨ha,hb⟩ := binIndex_range x j
  rcases lt_or_gt_of_ne hi with h|h
  · have hh : (wordIndex l:ℝ)+1 ≤ binIndex x j := by exact_mod_cast h
    rw [dyadicUnitRamp_eq_one (by linarith),dyadicUnitRamp_eq_one (by linarith),sub_self]
  have hh : (binIndex x j:ℝ)+1 ≤ wordIndex l := by exact_mod_cast h
  rw [dyadicUnitRamp_eq_zero (by linarith),dyadicUnitRamp_eq_zero (by linarith),sub_self]

end NonparametricBayes

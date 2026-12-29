/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CastilloShapes
public import NonparametricBayes.PolyaTree.RegularConsequences

/-! # Geometric lower growth and admissible multiscale weights
Castillo (2017), (9), p. 2079, and (10), p. 2080. The argument is
parent depth. The source uses child depth, one greater. The lower growth assumption does
not constrain the upper rate or require monotonicity.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

def geometricShape (δ : ℝ) (l : ℕ) : ℝ≥0 :=
  (max 8 ((2:ℝ)^(2*δ*(l+1:ℝ)))).toNNReal

def ShapeFloor (a : ℕ → ℝ≥0) (d : ℝ) :=
  ∀ l : ℕ, 1 ≤ (a l:ℝ)*(d^l)^2

theorem shapeFloor_geometricShape {δ : ℝ} (hδ : 0 < δ) :
    ShapeFloor (geometricShape δ) ((2:ℝ)^(-δ)) := by
  intro l
  rw [geometricShape,Real.coe_toNNReal _ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [← rpow_mul_natCast zero_le_two,← rpow_mul_natCast zero_le_two,← rpow_add zero_lt_two]
  apply one_le_rpow one_le_two
  push_cast
  linarith

theorem castilloShape_floor {δ : ℝ} (hδ : 0 < δ) :
    ShapeFloor (castilloShape δ) ((2:ℝ)^(-δ)) :=
  fun l => (le_add_of_nonneg_left (Nat.cast_nonneg l)).trans (castilloShape_mem_Icc_add_one hδ l).1

theorem ShapeFloor.positive {a : ℕ → ℝ≥0} {d : ℝ} (h : ShapeFloor a d) (l : ℕ) :
    0 < a l := by
  have hp := pos_of_mul_pos_left (zero_lt_one.trans_le (h l)) (sq_nonneg _)
  exact_mod_cast hp

theorem ShapeFloor.summable {a : ℕ → ℝ≥0} {d : ℝ} (h : ShapeFloor a d)
    (hd : d ∈ Ioo (0:ℝ) 1) : Summable (fun l => (a l:ℝ)⁻¹) := by
  have hd' : d^2 < 1 := by nlinarith [hd.1,hd.2]
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_
    (summable_geometric_of_lt_one (sq_nonneg d) hd')
  intro j
  have hp : 0 < (a j:ℝ) := by exact_mod_cast h.positive j
  rw [← pow_mul,mul_comm 2 j,pow_mul]
  field_simp
  linarith [h j]

theorem RegularPathTruth.processRegular_two_rpow {P : Measure (ℕ → Bool)} {α c C d : ℝ}
    {a : ℕ → ℝ≥0}
    (h : RegularPathTruth P α c C) (hs : ShapeFloor a d) :
    ProcessRegular P a ((2:ℝ)^(-α)) d (min c 1) C := by
  intro l
  refine ⟨(min_le_left _ _).trans (h l).1.1,(h l).2, (min_le_right _ _).trans ?_⟩
  linarith [hs l.length]

theorem tendsto_length : Tendsto (List.length (α := Bool)) cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  change {l : List Bool | ¬ n ≤ l.length}.Finite
  simpa only [not_le] using List.finite_length_lt Bool n

theorem weightedNull_of_growth {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hg : Tendsto (fun j : ℕ => w j / √(j:ℝ)) atTop atTop) :
    WeightedNull (fun l => w l.length) haarEnvelope := by
  have ht : Tendsto (fun j : ℕ => √(j:ℝ)/w j) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using (tendsto_inv_atTop_zero.comp hg)
  have hu := (ht.const_mul 2).comp tendsto_length
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact .of_forall fun l => div_nonneg (sqrt_nonneg _) (hw _).le
  filter_upwards [tendsto_length.eventually (eventually_ge_atTop 1)] with l hl
  have hh : (1:ℝ) ≤ l.length := by exact_mod_cast (show 1 ≤ l.length from hl)
  change √(l.length+2:ℝ)/w l.length ≤ 2*(√(l.length:ℝ)/w l.length)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hw _).le
  rw [sqrt_le_iff]
  exact ⟨by positivity,by rw [mul_pow,sq_sqrt (by positivity)];linarith⟩

end NonparametricBayes

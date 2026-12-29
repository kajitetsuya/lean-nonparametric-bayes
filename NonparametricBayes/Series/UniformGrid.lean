/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CellBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The uniform knot sequence on the half-open interval
GV (2017), pp. 233–234 and Appendix E.2, pp. 550–551.
Order one needs no extension convention for endpoint knots.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NonparametricBayes

/-- The uniform law on `[0, 1)`. -/
def unitBase : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

theorem isProbabilityMeasure_unitBase : IsProbabilityMeasure unitBase :=
  ⟨by simp [unitBase,Real.volume_Ico]⟩

/-- The cell `[i / J, (i + 1) / J)` of the uniform grid. -/
def gridBin {J : ℕ} (i : Fin J) : Set ℝ := Ico ((i.val:ℝ)/J) ((i.val+1:ℝ)/J)

theorem gridBin_subset {J : ℕ} (i : Fin J) : gridBin i ⊆ Ico (0:ℝ) 1 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast i.pos
  intro x hx
  refine ⟨le_trans (by positivity) hx.1,lt_of_lt_of_le hx.2 ?_⟩
  rw [div_le_iff₀ hj,one_mul]
  exact_mod_cast (show i.val+1 ≤ J from i.isLt)

theorem measureReal_unitBase_eq_one_div {J : ℕ} (i : Fin J) : unitBase.real (gridBin i) = 1/J := by
  rw [unitBase,measureReal_restrict_apply (show MeasurableSet (gridBin i) from measurableSet_Ico),
    inter_eq_self_of_subset_left (gridBin_subset i)]
  unfold gridBin
  rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg J)),← sub_div,add_sub_cancel_left]

theorem balancedCells_unitBase (J : ℕ) [NeZero J] :
    BalancedCells unitBase (fun i : Fin J => gridBin i) 1 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast (NeZero.pos J)
  refine ⟨fun _ => measurableSet_Ico,?_,?_⟩
  · unfold unitBase
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico
      (a := (0:ℝ)) (b := 1))] with x hx
    have hx' := mul_nonneg hx.1 hj.le
    have hi : ⌊x*J⌋₊ < J := (Nat.floor_lt hx').mpr (by simpa using mul_lt_mul_of_pos_right hx.2 hj)
    have he (i : Fin J) : x ∈ gridBin i ↔ ⌊x*J⌋₊ = i.val := by
      rw [gridBin,mem_Ico,div_le_iff₀ hj,lt_div_iff₀ hj,Nat.floor_eq_iff hx']
    exact ⟨⟨_,hi⟩,(he _).mpr rfl,fun i h => Fin.ext ((he i).mp h).symm⟩
  intro i
  rw [measureReal_unitBase_eq_one_div,Fintype.card_fin,one_mul,one_div,inv_inv]
  exact ⟨by positivity,le_rfl,le_rfl⟩

theorem gridBin_oscillation_le {J : ℕ} {α A : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ α) (hA : 0 ≤ A)
    (hf : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, |f y-f x| ≤ A*|y-x|^α)
    (i : Fin J) (x : ℝ) (hx : x ∈ gridBin i) (y : ℝ) (hy : y ∈ gridBin i) :
    |f y-f x| ≤ A*(J:ℝ)^(-α) := by
  have he : |y-x| ≤ 1/(J:ℝ) := by
    have hi : (i.val+1:ℝ)/J = i.val/J+1/(J:ℝ) := add_div _ _ _
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  refine (hf x (gridBin_subset i hx) y (gridBin_subset i hy)).trans
    (mul_le_mul_of_nonneg_left ?_ hA)
  rw [rpow_neg (Nat.cast_nonneg _),← inv_rpow (Nat.cast_nonneg _),← one_div]
  exact rpow_le_rpow (abs_nonneg _) he ha

end NonparametricBayes

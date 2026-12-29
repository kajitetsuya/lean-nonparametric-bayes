/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.UniformGrid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Transport of a signed density to a uniform cell
GV (2017), Appendix E.2, pp. 551–553. The factor K compensates
for the cell length 1/K. We integrate over half-open cells.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes
variable {K : ℕ}

def cellLift (m : Fin K) (g : ℝ → ℝ) :=
  (gridBin m).indicator (fun x => K*g (K*x-m.val))

theorem cellLift_measurable (m : Fin K) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (cellLift m g) := by
  apply Measurable.indicator _ measurableSet_Ico
  fun_prop

theorem cellLift_mem {m : Fin K} {g : ℝ → ℝ} {x : ℝ} (h : cellLift m g x ≠ 0) :
    x ∈ gridBin m := by
  by_contra hx
  exact h (indicator_of_notMem hx _)

theorem sub_val_mem_Ico_zero {m : Fin K} {x : ℝ} (hx : x ∈ gridBin m) :
    (K:ℝ)*x-m.val ∈ Ico (0:ℝ) 1 := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast m.pos
  rw [gridBin,mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk] at hx
  rw [mem_Ico,mul_comm]
  exact ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩

theorem abs_cellLift_le (m : Fin K) {g : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ y ∈ Ico (0:ℝ) 1, |g y| ≤ C) (x : ℝ) :
    |cellLift m g x| ≤ K*C := by
  by_cases hx : x ∈ gridBin m
  · rw [cellLift,indicator_of_mem hx,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg _ (sub_val_mem_Ico_zero hx)) (Nat.cast_nonneg _)
  rw [cellLift,indicator_of_notMem hx,abs_zero]
  positivity

theorem cellLift_integral (m : Fin K) (g f : ℝ → ℝ) :
    (∫ x, cellLift m g x*f x ∂unitBase) =
    ∫ y, g y*f ((m.val+y)/K) ∂unitBase := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast m.pos
  let h := fun y : ℝ => g y*f ((m.val+y)/K)
  have he (x : ℝ) : K*g (K*x-m.val)*f x = (K:ℝ)*h (K*x-m.val) := by
    unfold h
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hk.ne',mul_assoc]
  simp_rw [cellLift,← Set.indicator_mul_left _ _ f]
  rw [integral_indicator (show MeasurableSet (gridBin m) from measurableSet_Ico),unitBase,
    Measure.restrict_restrict_of_subset (gridBin_subset m)]
  simp_rw [he]
  have hl : (m.val:ℝ)/K ≤ ((m.val:ℝ)+1)/K :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk.le
  rw [integral_const_mul,gridBin,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hl,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_sub h,mul_div_cancel₀ _ hk.ne',
    mul_div_cancel₀ _ hk.ne',sub_self,add_sub_cancel_left,intervalIntegral.integral_of_le zero_le_one,
    integral_Ico_eq_integral_Ioc]

end NonparametricBayes

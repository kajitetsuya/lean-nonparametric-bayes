/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CellTransport
public import NonparametricBayes.Series.CellDualTable

/-! # Recovering a spline coefficient on an active cell
GV (2017), Lemma E.6, pp. 552–553. A dual on any one active
cell suffices. Its L¹ bound survives the change of variables.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes

variable {K r : ℕ} {C : ℝ} {g : (Fin r → Fin (2*r+1)) → ℝ → ℝ}

theorem cellLift_abs_integral (m : Fin K) (f : ℝ → ℝ) :
    (∫ x, |cellLift m f x| ∂unitBase) = ∫ y, |f y| ∂unitBase := by
  have he (x : ℝ) : |cellLift m f x| = cellLift m (fun y => |f y|) x := by
    by_cases h : x ∈ gridBin m
    · rw [cellLift,cellLift,indicator_of_mem h,indicator_of_mem h,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg K)]
    rw [cellLift,cellLift,indicator_of_notMem h,indicator_of_notMem h,abs_zero]
  simp_rw [he]
  simpa only [mul_one] using cellLift_integral m (fun y => |f y|) (fun _ => 1)

theorem IsCellDualTable.integral_unitBase_le (h : IsCellDualTable r g C)
    (m : Fin K) (i : Fin (r+1)) :
    (∫ x, |cellLift m (g (knotPattern m i)) x| ∂unitBase) ≤ C := by
  have hμ := isProbabilityMeasure_unitBase
  rw [cellLift_abs_integral]
  refine (integral_mono_ae (integrable_unitBase (h.1 _).abs)
    (integrable_const C) ?_).trans_eq (by simp)
  unfold unitBase
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
  exact h.2.1 _ _ hx

theorem IsCellDualTable.integral_unitBase_eq (h : IsCellDualTable r g C)
    (m : Fin K) (i : Fin (r+1)) (j : Fin (K+r)) :
    (∫ x, cellLift m (g (knotPattern m i)) x*splineBasis K r j x ∂unitBase) =
      if activeIndex m i = j then 1 else 0 := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast m.pos
  rw [cellLift_integral]
  have he (y : ℝ) : splineBasis K r j ((m.val+y)/K) = knotBasis K r j (m.val+y) := by
    rw [splineBasis,div_mul_cancel₀ _ hk.ne']
  simp_rw [he]
  by_cases hj : j ∈ Set.range (activeIndex (r := r) m)
  · obtain ⟨l,rfl⟩ := hj
    simp only [(activeIndex_injective m).eq_iff]
    exact h.2.2 m i l
  rw [ite_eq_right (fun hh => hj ⟨i,hh⟩)]
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  unfold unitBase
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with y hy
  have hz : knotBasis K r j (m.val+y) = 0 := by
    by_contra hn
    exact hj (mem_range_activeIndex_of_ne_zero m hy hn)
  rw [hz,mul_zero]

end NonparametricBayes

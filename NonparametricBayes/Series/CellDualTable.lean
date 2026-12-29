/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.DualTable
public import NonparametricBayes.Series.CellPowers
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # A uniform local dual system for clamped splines
GV (2017), Lemma E.6, pp. 552–553. A single finite table of
continuous functions recovers the active coefficients of
every mesh on a cell in local coordinates.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes

theorem exists_finite_continuous_bound {I : Type*} [Fintype I] {g : I → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∀ x ∈ Ico (0:ℝ) 1, |g i x| ≤ C := by
  have h (i : I) := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg i).continuousOn
  choose c hc using h
  refine ⟨1+∑ i, |c i|,le_add_of_nonneg_right (by positivity),?_⟩
  intro i x hx
  rw [← Real.norm_eq_abs]
  refine (hc i x (Ico_subset_Icc_self hx)).trans ((le_abs_self _).trans ?_)
  exact (Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem cellSpline_measurable {K r : ℕ} (m : Fin K) (i : Fin (r+1)) :
    Measurable (cellSpline r m i) := by
  have hm := measurable_splineValue K r (fun j _ => if (activeIndex m i).val = j then 1 else 0)
    (fun _ => measurable_const)
  exact hm.comp (measurable_const.add measurable_id)

theorem abs_cellSpline_le_one {K r : ℕ} (m : Fin K) (i : Fin (r+1)) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : |cellSpline r m i x| ≤ 1 := by
  have hh := (in_knot_cell m hx).1
  unfold cellSpline
  rw [abs_of_nonneg (knotBasis_nonneg hh _)]
  refine le_trans ?_ (splineValue_const r hh 1).le
  exact splineValue_mono r hh fun j _ _ => by split <;> norm_num

def IsCellDualTable (r : ℕ) (g : (Fin r → Fin (2*r+1)) → ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ a, Continuous (g a)) ∧ (∀ a, ∀ x ∈ Ico (0:ℝ) 1, |g a x| ≤ C) ∧
    ∀ {K : ℕ} (m : Fin K) (i j : Fin (r+1)),
      (∫ x, g (knotPattern m i) x*cellSpline r m j x ∂unitBase) = if i = j then 1 else 0

theorem exists_cellDualTable (r : ℕ) :
    ∃ (C : ℝ) (g : (Fin r → Fin (2*r+1)) → ℝ → ℝ), 1 ≤ C ∧ IsCellDualTable r g C := by
  obtain ⟨w,hw⟩ := exists_local_power_table_eq r
  have h (a : Fin r → Fin (2*r+1)) := exists_moment_polynomial (fun k => w k a)
  choose g hc hg using h
  obtain ⟨C,hC,hg'⟩ := exists_finite_continuous_bound hc
  refine ⟨C,g,hC,hc,hg',?_⟩
  intro K m i j
  have ht : PowerTable (cellSpline r m) (fun k l => w k (knotPattern m l)) := fun k => hw k m
  refine ht.integral_unitBase_eq_ite i _ (hg (knotPattern m i)) ?_ j
  intro l
  refine (integrable_unitBase (hc _)).mul_bdd (cellSpline_measurable m l).aestronglyMeasurable
    (c := 1) ?_
  unfold unitBase
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
  rw [Real.norm_eq_abs]
  exact abs_cellSpline_le_one m l hx

end NonparametricBayes

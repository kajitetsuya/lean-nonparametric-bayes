/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeKernel
public import NonparametricBayes.Series.ProjectiveEntropy

/-! # Cylinder projections of path laws
GV (2017), §3.6 and Theorem 3.16, pp. 44–45.
A positive reference mass common to all depth-n cells yields a
simple density matching the path law on all earlier cylinders.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace Ω]

theorem measurableSet_setOf_mem_pathCell {Y : Type*} [MeasurableSpace Y] {f : Y → ℕ → A}
    (hf : Measurable f)
    (n : ℕ) : MeasurableSet {z : Y × (ℕ → A) | z.2 ∈ pathCell (f z.1) n} := by
  change MeasurableSet {z : Y × (ℕ → A) | ∀ i, i < n → z.2 i = f z.1 i}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact MeasurableSet.iInter fun (_ : i < n) =>
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp (hf.comp measurable_fst))

theorem measurable_cell_mass (K : Kernel Ω (ℕ → A)) [IsMarkovKernel K] (n : ℕ) :
    Measurable (fun z : Ω × (ℕ → A) => K z.1 (pathCell z.2 n)) :=
  Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst)
    (measurableSet_setOf_mem_pathCell measurable_snd n)

variable {P μ : Measure (ℕ → A)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem pathCell_projection_eq (n : ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hcell : ∀ x, c * μ (pathCell x n) = 1)
    {S : Set (ℕ → A)} (hs : MeasurableSet S)
    (hu : ∀ x y, y ∈ pathCell x n → (y ∈ S ↔ x ∈ S)) :
    (∫⁻ x in S, c * P (pathCell x n) ∂μ) = P S := by
  let D := {z : (ℕ → A) × (ℕ → A) | z.2 ∈ pathCell z.1 n}
  have hd : MeasurableSet D := measurableSet_setOf_mem_pathCell measurable_id n
  let f := fun x y => D.indicator (fun _ => (1:ℝ≥0∞)) (x,y)
  have hm : Measurable (Function.uncurry f) := measurable_const.indicator hd
  have he (x) : P (pathCell x n) = ∫⁻ y, f x y ∂P := by
    change P (pathCell x n) = ∫⁻ y, (pathCell x n).indicator (fun _ => (1:ℝ≥0∞)) y ∂P
    rw [lintegral_indicator (measurableSet_pathCell _ _),setLIntegral_const,one_mul]
  rw [lintegral_const_mul' _ _ hc]
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul' _ _ hc,
    ← lintegral_indicator_one hs]
  refine lintegral_congr fun y => ?_
  have hfy : (fun x => f x y) = (pathCell y n).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    by_cases hxy : y ∈ pathCell x n
    · have hyx := (pathCell_iff y x n).mpr ((pathCell_iff x y n).mp hxy).symm
      exact (indicator_of_mem (show (x,y) ∈ D from hxy) _).trans (indicator_of_mem hyx (fun _ => (1:ℝ≥0∞))).symm
    · have hyx : x ∉ pathCell y n := fun h =>
        hxy ((pathCell_iff x y n).mpr ((pathCell_iff y x n).mp h).symm)
      exact (indicator_of_notMem (show (x,y) ∉ D from hxy) _).trans (indicator_of_notMem hyx (fun _ => (1:ℝ≥0∞))).symm
  rw [hfy,lintegral_indicator (measurableSet_pathCell _ _),setLIntegral_const,one_mul,
    Measure.restrict_apply (measurableSet_pathCell _ _)]
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy,inter_eq_left.mpr (fun x hx => (hu y x hx).mpr hy)]
    exact hcell y
  have hx : Disjoint (pathCell y n) S := disjoint_left.mpr fun x hx hv => hy ((hu y x hx).mp hv)
  rw [indicator_of_notMem hy,disjoint_iff_inter_eq_empty.mp hx,measure_empty,mul_zero]

end NonparametricBayes

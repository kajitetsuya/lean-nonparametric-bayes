/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import NonparametricBayes.Fractional.CommonPower
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Power means on a finite simplex
GV (2017), Theorem 8.36, p. 220. Domination by the finite sum
of likelihood ratios suffices for continuity of the mixture integral.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace NonparametricBayes
variable {J X : Type*} [Fintype J] [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {q : J → X → ℝ}

def finiteBlend (q : J → X → ℝ) (w : J → ℝ) (x : X) := ∑ j, w j * q j x

def blendPower (P : Measure X) (q : J → X → ℝ) (w : J → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (finiteBlend q w x)^t ∂P

omit [MeasurableSpace X] in
theorem finiteBlend_nonneg (hn : ∀ j x, 0 ≤ q j x) {w : J → ℝ} (hw : w ∈ mixWeights J)
    (x : X) : 0 ≤ finiteBlend q w x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw.1 j) (hn j x)

omit [MeasurableSpace X] in
theorem finiteBlend_power_le (hn : ∀ j x, 0 ≤ q j x) {w : J → ℝ} (hw : w ∈ mixWeights J)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (x : X) :
    ‖(finiteBlend q w x)^t‖ ≤ 1 + ∑ j, q j x := by
  have hx := finiteBlend_nonneg hn hw x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  rcases le_total (finiteBlend q w x) 1 with h|h
  · exact (Real.rpow_le_one hx h ht.1.le).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j x))
  refine (Real.rpow_le_self_of_one_le h ht.2.le).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine Finset.sum_le_sum fun j hj => mul_le_of_le_one_left (hn j x) ?_
  exact (Finset.single_le_sum (fun i _ => hw.1 i) hj).trans_eq hw.2

theorem blendPower_integrable (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {w : J → ℝ} (hw : w ∈ mixWeights J)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Integrable (fun x => (finiteBlend q w x)^t) P := by
  have hf : Integrable (finiteBlend q w) P :=
    integrable_finsetSum _ fun j _ => (hi j).const_mul _
  refine ((integrable_const (1:ℝ)).add (integrable_finsetSum Finset.univ
    (fun j _ => hi j))).mono' ?_ (Eventually.of_forall (finiteBlend_power_le hn hw ht))
  exact (hf.aemeasurable.pow_const t).aestronglyMeasurable

theorem continuousOn_blendPower (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun w => blendPower P q w t) (mixWeights J) := by
  intro w hw
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun z x => (finiteBlend q z x)^t) (f := fun x => (finiteBlend q w x)^t)
    (μ := P) (fun x => 1+∑ j, q j x) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (blendPower_integrable hi hn hz ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Eventually.of_forall (finiteBlend_power_le hn hz ht)
  · exact (integrable_const _).add (integrable_finsetSum _ (fun j _ => hi j))
  refine Eventually.of_forall fun x => ?_
  have h : Continuous (fun z => (finiteBlend q z x)^t) :=
    (Real.continuous_rpow_const ht.1.le).comp (by unfold finiteBlend; fun_prop)
  exact h.continuousWithinAt

theorem concaveOn_blendPower (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ConcaveOn ℝ (mixWeights J) (fun w => blendPower P q w t) := by
  refine ⟨mixWeights_convex J,?_⟩
  intro w hw z hz a b ha hb hab
  have h1 := blendPower_integrable hi hn hw ht
  have h2 := blendPower_integrable hi hn hz ht
  have h3 := blendPower_integrable hi hn ((mixWeights_convex J) hw hz ha hb hab) ht
  simp only [blendPower,smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_mono ((h1.const_mul a).add (h2.const_mul b)) h3 fun x => ?_
  have he : finiteBlend q (a • w + b • z) x =
      a*finiteBlend q w x + b*finiteBlend q z x := by
    simp [finiteBlend,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hh := (Real.concaveOn_rpow ht.1.le ht.2.le).2
    (show finiteBlend q w x ∈ Ici 0 from finiteBlend_nonneg hn hw x)
    (show finiteBlend q z x ∈ Ici 0 from finiteBlend_nonneg hn hz x) ha hb hab
  simpa only [Pi.add_apply,he,smul_eq_mul] using hh

end NonparametricBayes

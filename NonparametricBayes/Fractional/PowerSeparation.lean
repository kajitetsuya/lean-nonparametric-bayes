/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FinitePowerMean
public import NonparametricBayes.Divergence.GeometricKernel
public import Mathlib.Analysis.Convex.Combination

/-! # Uniform Chernoff order on a finite mixture family
GV (2017), equation (8.46) and proof of Theorem 8.36, pp. 220–221.
The order may depend on the finite family. This is enough for
the minimax testing argument, even for a larger uncountable cell.
-/
@[expose] public section
open MeasureTheory Filter Real Set
open scoped Topology
namespace NonparametricBayes

variable {J X : Type*} [Fintype J] [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {q : J → X → ℝ}

theorem continuousOn_blendPower_order (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {w : J → ℝ} (hw : w ∈ mixWeights J) :
    ContinuousOn (blendPower P q w) (Ioo 0 1) := by
  intro t ht
  refine tendsto_integral_filter_of_dominated_convergence (μ := P)
    (F := fun u x => (finiteBlend q w x)^u) (f := fun x => (finiteBlend q w x)^t)
    (fun x => 1+∑ j, q j x) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (blendPower_integrable hi hn hw hu).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact Eventually.of_forall (finiteBlend_power_le hn hw hu)
  · exact (integrable_const _).add (integrable_finsetSum _ (fun j _ => hi j))
  exact Eventually.of_forall fun _ =>
    (Real.continuousAt_const_rpow' ht.1.ne').continuousWithinAt

theorem convexOn_blendPower (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {w : J → ℝ} (hw : w ∈ mixWeights J) :
    ConvexOn ℝ (Ioo 0 1) (blendPower P q w) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro u hu v hv a b ha hb hab
  have ht := (convex_Ioo (0:ℝ) 1) hu hv ha hb hab
  have h1 := blendPower_integrable hi hn hw hu
  have h2 := blendPower_integrable hi hn hw hv
  simp only [blendPower,smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_mono (blendPower_integrable hi hn hw ht)
    ((h1.const_mul a).add (h2.const_mul b)) fun x => ?_
  rcases (finiteBlend_nonneg hn hw x).eq_or_lt with he|he
  · have hh : 0 < a*u+b*v := ht.1
    simp only [← he,Real.zero_rpow hh.ne',Real.zero_rpow hu.1.ne',
      Real.zero_rpow hv.1.ne',mul_zero,add_zero,le_refl]
  exact (convexOn_rpow_left he).2 (mem_univ _) (mem_univ _) ha hb hab

theorem exists_common_mixture_order (hi : ∀ j, Integrable (q j) P)
    (hn : ∀ j x, 0 ≤ q j x) {b : ℝ} (hw : (mixWeights J).Nonempty)
    (h : ∀ w ∈ mixWeights J, ∃ t ∈ Ioo (0:ℝ) 1, blendPower P q w t < b) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ w ∈ mixWeights J, blendPower P q w t < b :=
  exists_common_power hw (fun _ => continuousOn_blendPower hi hn)
    (fun _ => concaveOn_blendPower hi hn) (fun _ => continuousOn_blendPower_order hi hn)
    (fun _ => convexOn_blendPower hi hn) h

end NonparametricBayes

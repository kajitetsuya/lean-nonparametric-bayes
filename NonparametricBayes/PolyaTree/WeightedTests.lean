/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightedTruncation
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Bounded Lipschitz tests on weighted null sequences
Castillo (2017), Theorem 3, pp. 2080–2081, and (27), p. 2100.
No global measurability of a test on the ambient product is
required. Finite projections recover its values on the space.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NonparametricBayes

variable {I Ω : Type*} {w : I → ℝ} {F : (I → ℝ) → ℝ}

def WeightedTest (w : I → ℝ) (F : (I → ℝ) → ℝ) :=
  (∀ x, WeightedNull w x → |F x| ≤ 1) ∧
  ∀ x y, WeightedNull w x → WeightedNull w y → ∀ ε : ℝ, 0 < ε →
    (∀ i, |x i-y i| ≤ ε*w i) → |F x-F y| ≤ ε

def projectTest (s : Finset I) (x : I → ℝ) := (s : Set I).indicator x

theorem weightedNull_projectTest (w : I → ℝ) (s : Finset I) (x : I → ℝ) :
    WeightedNull w (projectTest s x) := by
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [show ∀ᶠ i in cofinite, i ∉ (s : Set I) from
    by simp [eventually_cofinite]] with i hi
  simp [projectTest,indicator_of_notMem hi]

theorem WeightedTest.continuous_project (hF : WeightedTest w F)
    (hw : ∀ i, 0 < w i) (s : Finset I) : Continuous (fun x => F (projectTest s x)) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε he => ?_
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, dist (y i) (x i) < ε/2*w i := by
    rw [eventually_all_finset]
    exact fun i _ => Metric.tendsto_nhds.mp
      (show Tendsto (fun y : I → ℝ => y i) (𝓝 x) (𝓝 (x i)) from (continuous_apply i).tendsto x) _
      (mul_pos (half_pos he) (hw i))
  filter_upwards [h] with y hy
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hF.2 _ _ (weightedNull_projectTest _ _ _) (weightedNull_projectTest _ _ _)
    (ε/2) (half_pos he) ?_) (half_lt_self he)
  intro i
  by_cases hi : i ∈ (s : Set I)
  · simp only [projectTest,indicator_of_mem hi]
    simpa only [Real.dist_eq] using (hy i hi).le
  simp only [projectTest,indicator_of_notMem hi,sub_zero,abs_zero]
  exact (mul_pos (half_pos he) (hw i)).le

theorem WeightedTest.tendsto_project (hF : WeightedTest w F)
    (hw : ∀ i, 0 < w i) {x : I → ℝ} (hx : WeightedNull w x) :
    Tendsto (fun s : Finset I => F (projectTest s x)) atTop (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hf : {i | ¬ dist (x i / w i) 0 < ε/2}.Finite :=
    Metric.tendsto_nhds.mp hx _ (half_pos he)
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hF.2 _ _ (weightedNull_projectTest _ _ _) hx
    (ε/2) (half_pos he) ?_) (half_lt_self he)
  intro i
  by_cases hi : i ∈ (s : Set I)
  · simp only [projectTest,indicator_of_mem hi,sub_self,abs_zero]
    exact (mul_pos (half_pos he) (hw i)).le
  have ht : dist (x i / w i) 0 < ε/2 := by
    by_contra hn
    exact hi (hs (hf.mem_toFinset.mpr hn))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (hw i),div_lt_iff₀ (hw i)] at ht
  simpa only [projectTest,indicator_of_notMem hi,zero_sub,abs_neg] using ht.le

theorem WeightedTest.integrable [Countable I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hF : WeightedTest w F) (hw : ∀ i, 0 < w i)
    {Y : Ω → I → ℝ} (hm : ∀ i, Measurable (fun ω => Y ω i))
    (hy : ∀ᵐ ω ∂μ, WeightedNull w (Y ω)) :
    Integrable (fun ω => F (Y ω)) μ := by
  refine Integrable.of_bound ?_ 1 (hy.mono fun ω h => by simpa only [Real.norm_eq_abs] using hF.1 _ h)
  exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
    (f := fun s ω => F (projectTest s (Y ω)))
    (fun s => ((hF.continuous_project hw s).measurable.comp
      (Measurable.of_eval hm)).aestronglyMeasurable)
    (hy.mono fun _ h => hF.tendsto_project hw h)

end NonparametricBayes

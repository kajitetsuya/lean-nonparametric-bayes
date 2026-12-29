/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.InflatedBase
public import NonparametricBayes.GaussianProcess.DesignPersistence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # A marginal contradiction to the printed strong approximation
GV (2017), Theorem 12.5, p. 366. The Kiefer process at a fixed nontrivial
coordinate divided by √n has a nondegenerate fixed normal law.
No independence from the posterior, or across rows, is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open Metric
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z B : ℕ → Ω → ℝ} {v : ℝ≥0}

theorem not_ae_tendsto_normal_mismatch (hv : v ≠ 0) (hz : ∀ n, Measurable (Z n))
    (hb : ∀ n, Measurable (B n)) (hl : ∀ᶠ n in atTop, P.map (B n) = gaussianReal 0 v)
    (ht : Tendsto (fun n => P {ω | 1 ≤ |Z n ω|}) atTop (𝓝 0)) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω-B n ω) atTop (𝓝 0) := by
  intro h
  have hh := tendstoInMeasure_of_tendsto_ae (f := fun n ω => Z n ω-B n ω)
    (g := fun _ => 0) (fun n => ((hz n).sub (hb n)).aestronglyMeasurable) h
  have hd := ht.add (tendstoInMeasure_iff_dist.mp hh 1 zero_lt_one)
  rw [zero_add] at hd
  have hp := normal_ball_positive 0 3 hv zero_lt_one
  refine hp.not_ge (ge_of_tendsto hd ?_)
  filter_upwards [hl] with n hn
  rw [← hn,Measure.map_apply (hb n) measurableSet_ball]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  have hu : |B n ω-3| < 1 := by simpa [mem_ball,Real.dist_eq] using hω
  simp only [mem_union,mem_ofPred_eq,Real.dist_eq,sub_zero]
  by_contra! he
  linarith [(abs_lt.mp he.1).2,(abs_lt.mp he.2).1,(abs_lt.mp hu).1]

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {S : Set Y} {F : ℕ → Ω → ProbabilityMeasure Y}
    {R : ℕ → Kernel X (ProbabilityMeasure Y)} [∀ n, IsMarkovKernel (R n)]

theorem not_ae_tendsto_sqrt_mul_evaluate_sub {Z : ℕ → Ω → X} {m : ℕ → X → ℝ}
    {a : ℕ → X → Measure Y} [∀ n x, IsFiniteMeasure (a n x)]
    (hz : ∀ n, Measurable (Z n)) (hf : ∀ n, Measurable (F n)) (hs : MeasurableSet S)
    (he : ∀ n, Measurable (m n))
    (h : ∀ᶠ n in atTop, Conditional P (Z n) (F n) (R n) ∧
      ∀ x, IsDirichletProcess (a n x) (R n x) ∧ (n:ℝ)^2 ≤ (a n x).real univ ∧
        m n x = (a n x).real S/(a n x).real univ)
    (hv : v ≠ 0) (hb : ∀ n, Measurable (B n))
    (hl : ∀ᶠ n in atTop, P.map (B n) = gaussianReal 0 v) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      √(n:ℝ)*(evaluate S (F n ω)-m n (Z n ω))-B n ω) atTop (𝓝 0) := by
  refine not_ae_tendsto_normal_mismatch hv (fun n => measurable_const.mul
    (((measurable_evaluate hs).comp (hf n)).sub ((he n).comp (hz n)))) hb hl ?_
  have ht := ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  simpa only [one_pow,mul_one,Function.comp_apply] using
    inflated_joint_le (a := a n) hn.1 (hz n) (hf n) hs (he n)
      (fun x => (hn.2 x).1) (fun x => (hn.2 x).2.1) (fun x => (hn.2 x).2.2) hp zero_lt_one

end NonparametricBayes.BridgeLimit

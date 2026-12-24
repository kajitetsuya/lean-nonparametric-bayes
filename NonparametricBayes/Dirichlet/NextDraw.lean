/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ProcessSampler

/-! # Iterating a Dirichlet process sampler
Theorem 4.6 of GV (2017), p. 62. The prior law may depend measurably on
the earlier observations. The total mass is fixed across earlier observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- One sampler step with a previous history y and a fresh observation x. -/
def nextDraw (R : Kernel Y (ProbabilityMeasure X)) [IsMarkovKernel R]
    (a b : ℝ≥0) : Kernel (Y × X) (ProbabilityMeasure X) :=
  let M := ((R.comap Prod.fst measurable_fst) ×ₖ
    Kernel.const (Y × X) (gammaCell a)) ×ₖ Kernel.const (Y × X) (gammaCell b)
  (Kernel.deterministic Prod.snd measurable_snd ×ₖ M).map (Function.uncurry reinforce)

theorem nextDraw_apply (R : Kernel Y (ProbabilityMeasure X)) [IsMarkovKernel R]
    (a b : ℝ≥0) (y : Y) (x : X) :
    nextDraw R a b (y,x) = reinforceKernel (R y) a b x := by
  have hr : Measurable (reinforce x) := measurable_reinforce.comp (measurable_const.prodMk measurable_id)
  ext s hs
  unfold nextDraw
  rw [Kernel.map_apply' _ measurable_reinforce _ hs,
    Kernel.deterministic_prod_apply' _ _ _ (measurable_reinforce hs),
    Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, Kernel.const_apply]
  exact (Measure.map_apply hr hs).symm

instance (R : Kernel Y (ProbabilityMeasure X)) [IsMarkovKernel R]
    (a b : ℝ≥0) : IsMarkovKernel (nextDraw R a b) where
  isProbabilityMeasure z := by
    obtain ⟨y,x⟩ := z
    rw [nextDraw_apply]
    infer_instance

theorem nextDraw_isPosterior (R : Kernel Y (ProbabilityMeasure X)) [IsMarkovKernel R]
    {y : Y} {α : Measure X} [IsFiniteMeasure α] (h : IsDirichletProcess α (R y)) :
    IsPosterior (R y) (sampleOnce X)
      ((nextDraw R (α univ).toNNReal 1).comap (Prod.mk y)
        (measurable_const.prodMk measurable_id)) := by
  have he : (nextDraw R (α univ).toNNReal 1).comap (Prod.mk y)
      (measurable_const.prodMk measurable_id) = reinforceKernel (R y) (α univ).toNNReal 1 := by
    ext x s _
    exact congrArg (fun m : Measure (ProbabilityMeasure X) => m s) (nextDraw_apply R _ _ y x)
  unfold IsPosterior
  rw [he]
  exact h.sampler_isPosterior

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.GaussianRunning
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Law of an ordered Gaussian series
GV (2017), Theorem 12.17, pp. 385–386. The limiting characteristic function includes the zero variance case.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0}

theorem measurePreserving_ordered (hm : ∀ i, Measurable (f i)) (hi : iIndepFun f μ)
    (hf : ∀ i, HasLaw (f i) (gaussianReal 0 (v i)) μ) (hv : Summable fun i => (v i:ℝ)) :
    MeasurePreserving (fun x => ordered fun i => f i x) μ
      (gaussianReal 0 (∑' i, (v i:ℝ)).toNNReal) := by
  have hg := ordered_measurable.comp (show Measurable (fun x i => f i x) from measurable_pi_iff.mpr hm)
  refine ⟨hg,Measure.ext_of_charFun (funext fun t => ?_)⟩
  let X := fun n => ∑ i ∈ Finset.range n, f i
  have hX (n : ℕ) := hasLaw_sum_range hm hi hf n
  have h : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (ordered fun i => f i x)) := by
    filter_upwards [ae_sumsTo_independent_gaussian hm hi hf hv] with x hx
    simpa only [X,Finset.sum_apply] using! hx
  have ht := (tendstoInDistribution_of_ae_tendsto (fun n => (hX n).aemeasurable)
    hg.aemeasurable h).tendsto_charFun t
  apply tendsto_nhds_unique ht
  simp_rw [fun n => (hX n).map_eq,charFun_gaussianReal,NNReal.coe_sum,
    Real.coe_toNNReal _ (tsum_nonneg (fun i => (v i).coe_nonneg))]
  have hs := Complex.continuous_ofReal.continuousAt.tendsto.comp hv.hasSum.tendsto_sum_nat
  exact (tendsto_const_nhds.sub ((hs.mul_const _).div_const _)).cexp

end NonparametricBayes.WhiteNoise

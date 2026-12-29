/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridExperiment
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Evaluating the common log likelihood on Gaussian proposals
Nieman and Szabó, arXiv:2504.03321v1, (3)–(8), PDF pp. 4–5.
With centered coefficients the response-linear term has mean
zero for every fixed sample. Only the pointwise prediction
variance remains.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped NNReal ENNReal Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_coeffLaw isProbabilityMeasure_pathComponent
    isProbabilityMeasure_pathPrior

variable {m n : ℕ}

def predictionVariance (S : Label m) (v : Axis m → ℝ≥0) (x : Point) :=
  ∑ i, (site S i).indicator (fun _ => (v i:ℝ)/weight m i) x

def dataCost (d : Data n) (S : Label m) (v : Axis m → ℝ≥0) :=
  ∑ i, predictionVariance S v (d.1 i) / 2

theorem predictionMoment (S : Label m) (v : Axis m → ℝ≥0) (x : Point) :
    Integrable (fun z => (signal S z x)^2) (coeffLaw v) ∧
    (∫ z, (signal S z x)^2 ∂coeffLaw v) = predictionVariance S v x := by
  let g (i : Axis m) (z : Coeff m) :=
    (site S i).indicator (fun _ => (z i)^2 / weight m i) x
  have he (i) : Integrable (g i) (coeffLaw v) ∧
      (∫ z, g i z ∂coeffLaw v) = (site S i).indicator (fun _ => (v i:ℝ)/weight m i) x := by
    by_cases h : x ∈ site S i
    · have hm := measurePreserving_coefficient_eval v i
      have hi := hm.integrable_comp_of_integrable (normal_pow_integrable 0 (v i) 2)
      have hh := integral_map (μ := coeffLaw v) hm.measurable.aemeasurable (f := fun y : ℝ => y^2) (by fun_prop)
      rw [hm.map_eq,normal_second_eq] at hh
      simp only [g,indicator_of_mem h]
      exact ⟨hi.div_const _,by rw [integral_div,← hh]⟩
    simp [g,h]
  have hb (z) : (signal S z x)^2 = ∑ i, g i z := (disjointFrame_design S).sq_cellSeries_eq_sum z x
  simp_rw [hb]
  refine ⟨integrable_finsetSum _ fun i _ => (he i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (he i).1]
  exact Finset.sum_congr rfl fun i _ => (he i).2

theorem logSample_mean (d : Data n) (S : Label m) (v : Axis m → ℝ≥0) :
    Integrable (logSample d) (pathComponent S v) ∧
      (∫ f, logSample d f ∂pathComponent S v) = -dataCost d S v := by
  have hm : Measurable (logSample d) := (logSample_measurable n).comp measurable_prodMk_left
  have hf : Measurable (signal S) := (measurable_encode m).comp measurable_prodMk_left
  rw [pathComponent_eq_map_signal,integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  let g (i : Fin n) (z : Coeff m) := d.2 i*signal S z (d.1 i)-(signal S z (d.1 i))^2/2
  have he (i) : Integrable (g i) (coeffLaw v) ∧ (∫ z, g i z ∂coeffLaw v) =
      -(predictionVariance S v (d.1 i)/2) := by
    have h₁ : Integrable (fun z => d.2 i*signal S z (d.1 i)) (coeffLaw v) :=
      ((isGaussianProcess_signal S v).hasGaussianLaw_eval _).integrable.const_mul _
    obtain ⟨h₂,h₃⟩ := predictionMoment S v (d.1 i)
    refine ⟨h₁.sub (h₂.div_const _),?_⟩
    unfold g
    rw [integral_sub h₁ (h₂.div_const _),integral_const_mul,signal_mean_eq_zero,integral_div,h₃,
      mul_zero,zero_sub]
  change Integrable (fun z => ∑ i, g i z) _ ∧ (∫ z, ∑ i, g i z ∂coeffLaw v) = _
  refine ⟨integrable_finsetSum _ fun i _ => (he i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (he i).1,dataCost,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (he i).2

def gridValue (d : Data n) (S : Label m) (v : Axis m → ℝ≥0) :=
  variationalValue (pathComponent S v) ((pathPrior m).withDensity (likelihood d))

theorem gridValue_eq (d : Data n) (S : Label m) {v : Axis m → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) :
    gridValue d S v = (↑(-dataCost d S v -
      ((∑ i, varianceCharge (v i)) + log (Fintype.card (Label m)))) : EReal) := by
  obtain ⟨hi,he⟩ := logSample_mean d S v
  obtain ⟨hq,hc⟩ := hierarchical_kl S hv
  have hm : Measurable (logSample d) := (logSample_measurable n).comp measurable_prodMk_left
  have hh :=
      variationalValue_logWeight_eq (pathPrior m) _ hq hm hi
        (lintegral_likelihood_mem_Ioo_zero _ d).2
  rw [he,hc] at hh
  exact hh

end NonparametricBayes.SpikeSlabGrid

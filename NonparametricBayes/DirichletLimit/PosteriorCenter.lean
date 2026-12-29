/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BootstrapLimit
public import NonparametricBayes.Dirichlet.BootstrapIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Posterior-mean centering
GV (2017), Theorem 12.2, pp. 364–365. A finite-sample bound uniform
over observables bounded by B. The outer integral defining the mean
is with respect to the law of the random measure.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X]

/-- The mean of an integral against a random probability measure equals
its predictive integral under the sole integrability hypothesis. -/
theorem predictive_integral (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D]
    {f : X → ℝ} (hf : Integrable f (sampleOnce X ∘ₘ D)) :
    (∫ p : ProbabilityMeasure X, ∫ x, f x ∂(p : Measure X) ∂D) =
      ∫ x, f x ∂(sampleOnce X ∘ₘ D) := by
  have hi := (Measure.integrable_compProd_snd_iff hf.aestronglyMeasurable).mpr hf
  have hh := Measure.integral_compProd hi
  have hm : AEStronglyMeasurable f ((D ⊗ₘ sampleOnce X).map Prod.snd) := by
    rw [← Measure.snd, Measure.snd_compProd]
    exact hf.aestronglyMeasurable
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hm]
  exact hh.symm

/-- The bootstrap is unbiased for the empirical average. -/
theorem integral_bayesianBootstrap_eq {I : Type*} [Fintype I] (x : I → X) (i : I)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ p : ProbabilityMeasure X, ∫ t, f t ∂(p : Measure X) ∂bayesianBootstrap x i) =
      (Fintype.card I : ℝ)⁻¹ * ∑ j, f (x j) := by
  have he : (sampleOnce X ∘ₘ bayesianBootstrap x i) =
      (Fintype.card I : ℝ≥0∞)⁻¹ • (∑ j, Measure.dirac (x j)) := by
    ext s hs
    rw [measure_bind_bayesianBootstrap_eq x i hs, smul_apply, smul_eq_mul, sum_apply,
      ENNReal.div_eq_inv_mul]
  have hi (j) : Integrable f (Measure.dirac (x j)) := integrable_dirac' hf.stronglyMeasurable (by finiteness)
  have : Nonempty I := ⟨i⟩
  have ht : Integrable f (sampleOnce X ∘ₘ bayesianBootstrap x i) := by
    rw [he]
    exact (integrable_finsetSum_measure.mpr (fun j _ => hi j)).smul_measure
      (ENNReal.inv_ne_top.mpr (by positivity))
  rw [predictive_integral _ ht, he, integral_smul_measure,
    integral_finsetSum_measure (fun j _ => hi j)]
  simp [integral_dirac' _ _ hf.stronglyMeasurable]

/-- The exact posterior mean differs from the empirical centering by at
most twice the bound times the prior fraction, for each data set. -/
theorem IsDirichletProcess.center_le {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    (h : IsDirichletProcess α D) {I : Type*} [Fintype I] (x : I → X) (i : I)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    |(∫ p : ProbabilityMeasure X, ∫ t, f t ∂(p : Measure X) ∂Q) -
      (Fintype.card I : ℝ)⁻¹ * ∑ j, f (x j)| ≤
      2 * B * (α.real univ / (α.real univ + Fintype.card I)) := by
  let F := fun p : ProbabilityMeasure X => ∫ t, f t ∂(p : Measure X)
  have hm : Measurable F :=
    (hf.stronglyMeasurable.integral_kernel (κ := sampleOnce X)).measurable
  have hb (p) : |F p| ≤ B := by
    have hi : Integrable f (p : Measure X) := Integrable.of_bound hf.aestronglyMeasurable B
      (.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB t)
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hi.abs (integrable_const _) hB).trans_eq (by simp))
  have : Nonempty I := ⟨i⟩
  have ha := ENNReal.toNNReal_pos h.1 (measure_ne_top _ _)
  have hn : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  have ht := abs_integral_betaProcessMixture_le_add D (bayesianBootstrap x i) ha hn hm hb
    (C := 2*B) (fun p q _ hv => abs_integral_convexDraw_le_two_mul p q hf hB hv)
  rw [h.weightedUpdate_eq_bootstrap_mixture x i hq, ← integral_bayesianBootstrap_eq x i hf]
  simp only [NNReal.coe_natCast] at ht
  exact ht

end NonparametricBayes

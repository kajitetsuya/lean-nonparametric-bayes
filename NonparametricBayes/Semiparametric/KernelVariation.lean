/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalNormalization
public import NonparametricBayes.Divergence.VariationDensity
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Measurable total variation for random finite measures
GV (2017), Theorems 12.8–9, pp. 371–376. The reference is allowed to depend on the observation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]

theorem measurable_variation (P Q : Kernel X Y) [IsFiniteKernel P] [IsFiniteKernel Q] :
    Measurable (fun x => tvDist (P x) (Q x)) := by
  let M := P+Q
  have h₁ := P.measurable_rnDeriv M
  have h₂ := Q.measurable_rnDeriv M
  let f := fun z : X × Y =>
    |(P.rnDeriv M z.1 z.2).toReal - (Q.rnDeriv M z.1 z.2).toReal|
  have hf : Measurable f := continuous_abs.measurable.comp
    (h₁.ennreal_toReal.sub h₂.ennreal_toReal)
  have he (x : X) : tvDist (P x) (Q x) = ∫ y, f (x,y) ∂M x := by
    have hp : P x ≤ M x := fun s => by
      change P x s ≤ (P x + Q x) s
      rw [add_apply];exact le_self_add
    have hq : Q x ≤ M x := fun s => by
      change Q x s ≤ (P x + Q x) s
      rw [add_apply];exact le_add_self
    rw [tvDist_density (Measure.absolutelyContinuous_of_le hp) (Measure.absolutelyContinuous_of_le hq)]
    refine integral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := M) (a := x),
      Kernel.rnDeriv_eq_rnDeriv_measure (κ := Q) (η := M) (a := x)] with y hy hy'
    unfold f
    rw [hy,hy']
  simp_rw [he]
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := M)).measurable

theorem variation_integrable (P Q : Kernel X Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => tvDist (P x) (Q x)) μ := by
  refine Integrable.of_bound (measurable_variation P Q).aestronglyMeasurable 2 ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg tvDist_nonneg]
  simpa [one_add_one_eq_two] using (tvDist_le_add (μ := P x) (ν := Q x))

end NonparametricBayes.LocalAsymptoticNormality

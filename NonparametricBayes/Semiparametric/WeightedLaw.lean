/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.WeightedLimit

/-! # Weak convergence on the Borel space of square-summable coordinates
GV (2017), Theorem 12.16, p. 385. The same coupling is available before applying any continuous statistic.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology BoundedContinuousFunction

variable {J : Type*} [Countable J] [MeasurableSpace (Space J)] [BorelSpace (Space J)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Type*} {l : Filter A} [l.IsCountablyGenerated]
    {X : A → Ω → J → ℝ} {Z : Ω → J → ℝ} {w : J → ℝ≥0}

omit [IsProbabilityMeasure μ] in
theorem integral_encodedLaw_eq_integral_encode {P : Measure (J → ℝ)} [IsProbabilityMeasure P]
    (hz : MeasurePreserving Z μ P) (w : J → ℝ≥0) (f : Space J →ᵇ ℝ) :
    (∫ x, f x ∂(encodedLaw w P : Measure (Space J))) =
      ∫ z, f (encode w (Z z)) ∂μ := by
  change (∫ x, f x ∂P.map (encode w)) = _
  rw [integral_map (stronglyMeasurable_encode w).measurable.aemeasurable
    f.continuous.stronglyMeasurable.aestronglyMeasurable]
  have hm := f.continuous.comp_stronglyMeasurable (stronglyMeasurable_encode w)
  rw [← hz.map_eq,integral_map hz.measurable.aemeasurable hm.aestronglyMeasurable]

theorem tendsto_encodedLaw_of_coupled {P : A → Measure (J → ℝ)} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Measure (J → ℝ)} [IsProbabilityMeasure Q]
    (hx : ∀ i, MeasurePreserving (X i) μ (P i))
    (hz : MeasurePreserving Z μ Q)
    (hc : ∀ᵐ z ∂μ, Tendsto (fun i => encode w (X i z)) l (𝓝 (encode w (Z z)))) :
    Tendsto (fun i => encodedLaw w (P i)) l (𝓝 (encodedLaw w Q)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (i) := integral_encodedLaw_eq_integral_encode (hx i) w f
  simp_rw [he,integral_encodedLaw_eq_integral_encode hz w f]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) ?_ ?_
    (integrable_const _) ?_
  · exact .of_forall fun i => (f.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_encode w).comp_measurable (hx i).measurable)).aestronglyMeasurable
  · exact .of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _
  exact hc.mono fun z h => (f.continuous.tendsto _).comp h

end NonparametricBayes.WhiteNoise

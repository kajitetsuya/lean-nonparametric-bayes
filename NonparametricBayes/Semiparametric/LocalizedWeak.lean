/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceTight
public import NonparametricBayes.Consistency.OuterLimit

/-! # Reading a localized transform as a weak limit
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF pp. 8 and 35–36. Truncating the statistic to zero adds the omitted mass to its Laplace transform. The missing term has no asymptotic cost.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology BoundedContinuousFunction
variable {X I : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- The law of the measurable function `f` under `P`. -/
def law (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hm : Measurable f) :
    ProbabilityMeasure ℝ := ⟨P.map f,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
      inferInstance⟩

theorem truncated_transform_eq {f : X → ℝ} (hm : Measurable f) {S : Set X}
    (hS : MeasurableSet S) (t : ℝ) :
    laplace (law P (hm.indicator hS)) t = (∫⁻ x in S, expo t (f x) ∂P) + P Sᶜ := by
  change (∫⁻ x, expo t x ∂P.map (S.indicator f)) = _
  rw [lintegral_map (expo_measurable t) (hm.indicator hS)]
  have he : (fun x => expo t (S.indicator f x)) =
      fun x => S.indicator (fun z => expo t (f z)) x + Sᶜ.indicator (fun _ => (1:ℝ≥0∞)) x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx,expo]
  rw [he,lintegral_add_right _ (measurable_const.indicator hS.compl),
    lintegral_indicator hS,lintegral_indicator hS.compl,setLIntegral_const,one_mul]

theorem integral_law {f : X → ℝ} (hf : Measurable f) (g : ℝ →ᵇ ℝ) :
    (∫ y, g y ∂(law P hf : Measure ℝ)) = ∫ x, g (f x) ∂P :=
  integral_map hf.aemeasurable g.continuous.stronglyMeasurable.aestronglyMeasurable

theorem transfer_error_le {f h : X → ℝ} (hf : Measurable f) (hh : Measurable h)
    {S : Set X} (hS : MeasurableSet S) (he : EqOn f h S) (g : ℝ →ᵇ ℝ) :
    dist (∫ y, g y ∂(law P hf : Measure ℝ)) (∫ y, g y ∂(law P hh : Measure ℝ)) ≤
      2*‖g‖*(P Sᶜ).toReal := by
  have hi {u : X → ℝ} (hu : Measurable u) : Integrable (fun x => g (u x)) P :=
    Integrable.mono' (integrable_const ‖g‖) (g.measurable.comp hu).aestronglyMeasurable
      (ae_of_all _ fun _ => g.norm_coe_le_norm _)
  rw [integral_law,integral_law,dist_eq_norm,← integral_sub (hi hf) (hi hh)]
  have hb := (integrable_const (μ := P) (2*‖g‖)).indicator hS.compl
  refine (norm_integral_le_of_norm_le hb (ae_of_all _ fun x => ?_)).trans_eq ?_
  · by_cases hx : x ∈ S
    · simp [hx,he hx]
    rw [indicator_of_mem (mem_compl hx)]
    exact (norm_sub_le _ _).trans (by linarith [g.norm_coe_le_norm (f x),g.norm_coe_le_norm (h x)])
  rw [integral_indicator hS.compl,setIntegral_const,smul_eq_mul,measureReal_def,mul_comm]

end NonparametricBayes.FractionalPosterior

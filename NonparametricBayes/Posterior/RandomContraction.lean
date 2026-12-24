/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.ContractiveLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Invariant laws under random maps
For the distributional equation of GV (2017), Lemma 4.13, p. 73.
A random map need only contract distances in expectation. Its component
maps may expand on part of the innovation space.
-/
@[expose] public section
open MeasureTheory Set
open scoped NNReal
namespace NonparametricBayes

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] {η : Measure Ω} [IsProbabilityMeasure η]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Average contraction of pointwise Lipschitz factors implies uniqueness
of a stationary law, without a moment assumption on either candidate. -/
theorem law_ext_random_contraction {F : X → Ω → X} (hF : Measurable (Function.uncurry F))
    {c : Ω → ℝ≥0} (hc : Integrable (fun ω => (c ω : ℝ)) η)
    (hr : (∫ ω, (c ω : ℝ) ∂η) < 1)
    (hl : ∀ᵐ ω ∂η, LipschitzWith (c ω) (fun x => F x ω))
    (hμ : (μ.prod η).map (Function.uncurry F) = μ)
    (hν : (ν.prod η).map (Function.uncurry F) = ν) : μ = ν := by
  let r : ℝ≥0 := ⟨∫ ω, (c ω : ℝ) ∂η, integral_nonneg (fun ω => (c ω).coe_nonneg)⟩
  apply law_ext_contractive (r := r) (show (r : ℝ) < (↑(1 : ℝ≥0) : ℝ) from hr)
  intro f C k hb hk
  let g := fun x => ∫ ω, f (F x ω) ∂η
  have hm : Measurable (fun p : X × Ω => f (F p.1 p.2)) := hk.continuous.measurable.comp hF
  have hi (x) : Integrable (fun ω => f (F x ω)) η :=
    Integrable.mono' (integrable_const C)
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun ω => hb _)
  have he (P : Measure X) [IsProbabilityMeasure P]
      (hs : (P.prod η).map (Function.uncurry F) = P) :
      (∫ x, g x ∂P) = ∫ x, f x ∂P := by
    have ht : Integrable (fun p : X × Ω => f (F p.1 p.2)) (P.prod η) :=
      Integrable.mono' (integrable_const C) hm.aestronglyMeasurable (.of_forall fun _ => hb _)
    refine (integral_prod _ ht).symm.trans ?_
    exact (integral_map hF.aemeasurable hk.continuous.measurable.aestronglyMeasurable).symm.trans
      (by rw [hs])
  refine ⟨g, ?_, ?_, he μ hμ, he ν hν⟩
  · intro x
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono (hi x).norm (integrable_const C) (fun ω => hb _)).trans_eq (by simp)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold g
  rw [dist_eq_norm, ← integral_sub (hi x) (hi y)]
  apply (norm_integral_le_integral_norm _).trans
  have hm' := hc.mul_const ((k : ℝ) * dist x y)
  refine (integral_mono_ae ((hi x).sub (hi y)).norm hm' ?_).trans_eq ?_
  · filter_upwards [hl] with ω hw
    rw [Pi.sub_apply, ← dist_eq_norm]
    apply (hk.dist_le_mul _ _).trans
    exact (mul_le_mul_of_nonneg_left (hw.dist_le_mul x y) k.coe_nonneg).trans_eq (by ring)
  rw [integral_mul_const, NNReal.coe_mul, mul_assoc]
  rfl

end NonparametricBayes

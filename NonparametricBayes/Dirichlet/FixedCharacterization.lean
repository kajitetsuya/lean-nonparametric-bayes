/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.FixedProjection
public import NonparametricBayes.Posterior.FiniteBase
public import NonparametricBayes.Dirichlet.GammaUnique

/-! # Characterization by the independent gamma update
GV (2017), Lemma 4.13, p. 73. Compare with the known atomic law
separately on each partition. No existence theorem on the original space
is used in the identification direction.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {H α : Measure X} [IsProbabilityMeasure H] [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

theorem gammaInnovation_map (m b : ℝ≥0) {f : X → Y} (hf : Measurable f) :
    (gammaInnovation H m b).map (Prod.map id (Prod.map id f)) =
      gammaInnovation (H.map f) m b := by
  unfold gammaInnovation
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hf), Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

/-- A solution of the gamma-weighted affine equation is a Dirichlet
process. Only the finite label spaces require a reference law. -/
theorem isDirichletProcess_of_gammaFixed (hα : α univ ≠ 0) (hH : H = (α univ)⁻¹ • α)
    (h : IsAtomicFixed D (gammaInnovation H (α univ).toNNReal 1)
      (fun z => z.1 / (z.1 + z.2.1)) (fun z => z.2.1 / (z.1 + z.2.1))
      (fun z => z.2.2)) :
    IsDirichletProcess α D := by
  classical
  refine ⟨hα, ?_⟩
  intro I _ _ _ f hf
  let m := (α univ).toNNReal
  have hm : 0 < m := ENNReal.toNNReal_pos hα (measure_ne_top _ _)
  have he : (α.map f) univ = α univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ]
  obtain ⟨Q,hQ,_⟩ := existsUnique_dirichlet_finite (α.map f) (by rw [he]; exact hα)
  have hp : H.map f = ((α.map f) univ)⁻¹ • α.map f := by
    rw [he,hH,Measure.map_smul]
    exact hf.aemeasurable
  have hp' : IsProbabilityMeasure (H.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hs : reinforceKernel (Q : Measure _) m 1 ∘ₘ (H.map f) = (Q : Measure _) := by
    have hh := hQ.stationary_eq
    rw [← hp, he] at hh
    exact hh
  have hq := isAtomicFixed_of_gamma hm zero_lt_one hs
  have hc : Measurable (fun z : ℝ × ℝ × X => z.1 / (z.1 + z.2.1)) := by fun_prop
  obtain ⟨hi,hr⟩ := integrable_and_integral_norm_lt_one hc
    (gammaInnovation_contraction (H := H) hm (show (0 : ℝ≥0) < 1 from zero_lt_one))
  have hshape : partitionShape id (α.map f) = partitionShape f α := by
    funext i
    simp only [partitionShape, preimage_id, Measure.map_apply hf (measurableSet_singleton i)]
  rw [← hshape, ← hQ.2 I id measurable_id]
  exact h.projection_eq hf measurable_id hq hc (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) hi hr (measurable_id.prodMap (measurable_id.prodMap hf))
    (gammaInnovation_map m 1 hf) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Equivalence with the stationary law equation. The old gamma shape is
the base total, and the new shape is one. -/
theorem dirichletProcess_iff_stationary (hα : α univ ≠ 0) :
    IsDirichletProcess α D ↔
      reinforceKernel D (α univ).toNNReal 1 ∘ₘ ((α univ)⁻¹ • α) = D := by
  refine ⟨fun h => h.stationary_eq, fun h => ?_⟩
  have hp : IsProbabilityMeasure ((α univ)⁻¹ • α) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hα (measure_ne_top _ _)]⟩
  exact isDirichletProcess_of_gammaFixed hα rfl (isAtomicFixed_of_gamma
    (ENNReal.toNNReal_pos hα (measure_ne_top _ _)) zero_lt_one h)

end NonparametricBayes

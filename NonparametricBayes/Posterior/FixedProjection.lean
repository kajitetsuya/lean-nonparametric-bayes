/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.AffineLaw

/-! # Comparing fixed points over different state and innovation spaces
A projection argument for GV (2017), Lemma 4.13, p. 73. It suffices
to match the innovations seen on the partition being tested.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes

variable {X Y Ω Λ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    {η : Measure Ω} [IsProbabilityMeasure η] {ρ : Measure Λ}
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    {Q : Measure (ProbabilityMeasure Y)} [IsProbabilityMeasure Q]
    {c u : Ω → ℝ} {a : Ω → X} {c' u' : Λ → ℝ} {a' : Λ → Y}

/-- Match two finite-dimensional laws through a map on innovations.
Only the coefficients and labels after projection have to match. -/
theorem IsAtomicFixed.projection_eq {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [DecidableEq I] {f : X → I} {g : Y → I}
    (hf : Measurable f) (hg : Measurable g)
    (hD : IsAtomicFixed D η c u a) (hQ : IsAtomicFixed Q ρ c' u' a')
    (hc : Measurable c) (hu : Measurable u) (ha : Measurable a)
    (hc' : Measurable c') (hu' : Measurable u') (ha' : Measurable a')
    (hi : Integrable c η) (hr : (∫ ω, ‖c ω‖ ∂η) < 1)
    {k : Ω → Λ} (hk : Measurable k) (hm : η.map k = ρ)
    (ec : ∀ ω, c' (k ω) = c ω) (eu : ∀ ω, u' (k ω) = u ω)
    (ea : ∀ ω, g (a' (k ω)) = f (a ω)) :
    D.map (partitionVector f) = Q.map (partitionVector g) := by
  let B := fun ω i => if i = f (a ω) then u ω else 0
  have hb : Measurable B := by
    apply Measurable.of_eval
    intro i
    have he : MeasurableSet {ω | i = f (a ω)} := by
      simpa [Set.preimage, eq_comm] using (hf.comp ha) (measurableSet_singleton i)
    exact Measurable.ite he hu measurable_const
  have h₁ : IsProbabilityMeasure (D.map (partitionVector f)) :=
    ⟨by rw [Measure.map_apply (measurable_partitionVector hf) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have h₂ : IsProbabilityMeasure (Q.map (partitionVector g)) :=
    ⟨by rw [Measure.map_apply (measurable_partitionVector hg) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  apply law_ext_random_affine hc hb hi hr (hD I f hf)
  let F := fun z : (I → ℝ) × Λ =>
    c' z.2 • z.1 + fun i => if i = g (a' z.2) then u' z.2 else 0
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    have hs : MeasurableSet {z : (I → ℝ) × Λ | i = g (a' z.2)} := by
      simpa only [Set.preimage, Function.comp_apply, mem_singleton_iff, eq_comm] using
        (hg.comp (ha'.comp measurable_snd)) (measurableSet_singleton i)
    change Measurable (fun z : (I → ℝ) × Λ =>
      c' z.2 * z.1 i + if i = g (a' z.2) then u' z.2 else 0)
    exact ((hc'.comp measurable_snd).mul ((measurable_pi_apply i).comp measurable_fst)).add
      (Measurable.ite hs (hu'.comp measurable_snd) measurable_const)
  let M := Q.map (partitionVector g)
  have he : (M.prod η).map (Prod.map id k) = M.prod ρ := by
    rw [← Measure.map_prod_map M _ measurable_id hk, Measure.map_id, hm]
  have hx : (M.prod ρ).map F = M := hQ I g hg
  rw [← he, Measure.map_map hF (measurable_id.prodMap hk)] at hx
  refine Eq.trans (congrArg (fun l => (M.prod η).map l) ?_) hx
  funext z i
  simp only [Function.comp_apply, F, Prod.map_fst, Prod.map_snd, id_eq, ec, eu, ea, B]

end NonparametricBayes

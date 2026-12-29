/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.AffineLaw
public import NonparametricBayes.Dirichlet.Stationary

/-! # The gamma form of the Dirichlet process fixed point
GV (2017), Lemma 4.13, p. 73. Keep the ratio of two independent gammas
explicit, avoiding a beta density or a choice of simplex coordinates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] {H : Measure X} [IsProbabilityMeasure H]

/-- Joint innovation law. The first two components give old and new
unnormalized weights and the last component is the independent location. -/
def gammaInnovation (H : Measure X) (m b : ℝ≥0) : Measure (ℝ × ℝ × X) :=
  (gammaCell m).prod ((gammaCell b).prod H)

instance (m b : ℝ≥0) : IsProbabilityMeasure (gammaInnovation H m b) := by
  unfold gammaInnovation
  infer_instance

omit [IsProbabilityMeasure H] in
theorem gammaInnovation_pos {m b : ℝ≥0} (hm : 0 < m) (hb : 0 < b) :
    ∀ᵐ z ∂gammaInnovation H m b, 0 < z.1 ∧ 0 < z.2.1 := by
  have ht : ∀ᵐ t ∂gammaCell m, 0 < t := (gammaCell_support _).mono fun _ h => h.2.mpr hm
  have hu : ∀ᵐ t ∂gammaCell b, 0 < t := (gammaCell_support _).mono fun _ h => h.2.mpr hb
  exact (Measure.quasiMeasurePreserving_fst.ae ht).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hu))

/-- Express the kernel mixture using an innovation independent of the old law. -/
theorem map_reinforce_eq_bind_reinforceKernel (m b : ℝ≥0) :
    (D.prod (gammaInnovation H m b)).map
      (fun z => reinforce z.2.2.2 ((z.1,z.2.1), z.2.2.1)) =
      reinforceKernel D m b ∘ₘ H := by
  let F := fun z : (ProbabilityMeasure X) × ℝ × ℝ × X =>
    reinforce z.2.2.2 ((z.1,z.2.1), z.2.2.1)
  have hf : Measurable F := measurable_reinforce.comp (measurable_snd.snd.snd.prodMk
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst))
  change (D.prod ((gammaCell m).prod ((gammaCell b).prod H))).map F = _
  rw [← Measure.prodAssoc_prod, Measure.map_map hf MeasurableEquiv.prodAssoc.measurable,
    ← Measure.prodAssoc_prod, Measure.map_map (hf.comp MeasurableEquiv.prodAssoc.measurable)
      MeasurableEquiv.prodAssoc.measurable]
  let G := fun z : ((ProbabilityMeasure X × ℝ) × ℝ) × X => reinforce z.2 z.1
  have hg : Measurable G := measurable_reinforce.comp measurable_swap
  change (((D.prod (gammaCell m)).prod (gammaCell b)).prod H).map G = _
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply_symm (hg hs),
    Measure.bind_apply hs (reinforceKernel D m b).aemeasurable]
  apply lintegral_congr
  intro x
  have hr : Measurable (reinforce x) := measurable_reinforce.comp (measurable_const.prodMk measurable_id)
  exact (Measure.map_apply hr hs).symm

/-- Every invariant law for gamma reinforcement solves the finite-dimensional
affine equations, even when the location space has no topology. -/
theorem isAtomicFixed_of_gamma {m b : ℝ≥0} (hm : 0 < m) (hb : 0 < b)
    (hs : reinforceKernel D m b ∘ₘ H = D) :
    IsAtomicFixed D (gammaInnovation H m b) (fun z => z.1 / (z.1 + z.2.1))
      (fun z => z.2.1 / (z.1 + z.2.1)) (fun z => z.2.2) := by
  intro I _ _ _ _ f hf
  let η := gammaInnovation H m b
  let c := fun z : ℝ × ℝ × X => z.1 / (z.1 + z.2.1)
  let u := fun z : ℝ × ℝ × X => z.2.1 / (z.1 + z.2.1)
  let F := fun z : (I → ℝ) × (ℝ × ℝ × X) =>
    c z.2 • z.1 + fun i => if i = f z.2.2.2 then u z.2 else 0
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    have hi : MeasurableSet {z : (I → ℝ) × (ℝ × ℝ × X) | i = f z.2.2.2} := by
      simpa only [Set.preimage, Function.comp_apply, mem_singleton_iff, eq_comm] using
        (hf.comp measurable_snd.snd.snd) (measurableSet_singleton i)
    change Measurable (fun z : (I → ℝ) × ℝ × ℝ × X => c z.2 * z.1 i + if i = f z.2.2.2 then u z.2 else 0)
    exact Measurable.add (by unfold c; fun_prop)
      (Measurable.ite hi (by unfold u; fun_prop) measurable_const)
  let G := fun z : (ProbabilityMeasure X) × ℝ × ℝ × X =>
    reinforce z.2.2.2 ((z.1,z.2.1), z.2.2.1)
  have hg : Measurable G := measurable_reinforce.comp (measurable_snd.snd.snd.prodMk
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst))
  have he : (D.prod η).map G = D := (map_reinforce_eq_bind_reinforceKernel m b).trans hs
  have hp := measurable_partitionVector hf
  change ((D.map (partitionVector f)).prod η).map F = _
  have hid : ((D.map (partitionVector f)).prod η) =
      (D.prod η).map (Prod.map (partitionVector f) id) := by
    rw [← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]
  conv_rhs => rw [← he]
  rw [hid,
    Measure.map_map hF (hp.prodMap measurable_id), Measure.map_map hp hg]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (gammaInnovation_pos (H := H) hm hb)] with z hz
  symm
  change partitionVector f (reinforce z.2.2.2 ((z.1,z.2.1),z.2.2.1)) = _
  rw [partitionVector_eq_reinforceVector hf _ _ ⟨hz.1,hz.2.le⟩]
  funext i
  exact reinforceVector_apply _ _ (partitionVector_sum hf z.1) _ _ _

end NonparametricBayes

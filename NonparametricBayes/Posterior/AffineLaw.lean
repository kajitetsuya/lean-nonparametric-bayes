/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.RandomContraction
public import NonparametricBayes.Posterior.PartitionLaw

/-! # Random affine recursions and fixed points of random measures
GV (2017), Lemma 4.13, p. 73. Uniqueness uses the expected absolute
multiplier. The new point and its coefficient may depend on the multiplier.
-/
@[expose] public section
open MeasureTheory Set
open scoped NNReal
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} [IsProbabilityMeasure η]
    {c : Ω → ℝ}

/-- The additive term can have arbitrary tails. -/
theorem law_ext_random_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b : Ω → E}
    (hc : Measurable c) (hb : Measurable b) (hi : Integrable c η)
    (hr : (∫ ω, ‖c ω‖ ∂η) < 1)
    (hμ : (μ.prod η).map (fun z => c z.2 • z.1 + b z.2) = μ)
    (hν : (ν.prod η).map (fun z => c z.2 • z.1 + b z.2) = ν) : μ = ν := by
  let F := fun x ω => c ω • x + b ω
  have hm : Measurable (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  apply law_ext_random_contraction (F := F) (c := fun ω => ‖c ω‖₊) hm hi.norm hr _ hμ hν
  apply Filter.Eventually.of_forall
  intro ω
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold F
  rw [dist_add_right]
  exact dist_smul_le (c ω) x y

variable {X : Type*} [MeasurableSpace X] {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] {u : Ω → ℝ} {a : Ω → X}

/-- A random measure fixed point in finite partition coordinates. This
also expresses recursions that are known only in finite-dimensional law. -/
def IsAtomicFixed (D : Measure (ProbabilityMeasure X)) (η : Measure Ω)
    (c u : Ω → ℝ) (a : Ω → X) : Prop :=
  ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]
    (f : X → I), Measurable f →
    ((D.map (partitionVector f)).prod η).map
      (fun z => c z.2 • z.1 + fun i => if i = f (a z.2) then u z.2 else 0) =
        D.map (partitionVector f)

/-- Identification needs no topology on the atom space. -/
theorem IsAtomicFixed.unique {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    (hD : IsAtomicFixed D η c u a) (hQ : IsAtomicFixed Q η c u a)
    (hc : Measurable c) (hu : Measurable u) (ha : Measurable a)
    (hi : Integrable c η) (hr : (∫ ω, ‖c ω‖ ∂η) < 1) : D = Q := by
  classical
  apply law_ext_partitions
  intro I _ _ _ f hf
  let b := fun ω i => if i = f (a ω) then u ω else 0
  have hb : Measurable b := by
    apply Measurable.of_eval
    intro i
    have he : MeasurableSet {ω | i = f (a ω)} := by
      simpa [Set.preimage, eq_comm] using (hf.comp ha) (measurableSet_singleton i)
    exact Measurable.ite he hu measurable_const
  have hp (P : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure P] :
      IsProbabilityMeasure (P.map (partitionVector f)) :=
    ⟨by rw [Measure.map_apply (measurable_partitionVector hf) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  exact law_ext_random_affine hc hb hi hr (hD I f hf) (hQ I f hf)

end NonparametricBayes

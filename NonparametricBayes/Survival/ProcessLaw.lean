/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.KnownJumps

/-! # Sums of fixed jumps and a Poisson process, and conjugacy
GV (2017), Theorem 13.15, p. 409. The law of a random measure is given by a countable family of fixed times with independent marks and by the intensity of an independent Poisson process. Given censored data and the parameter, the posterior law has the same form. The new failure times are added to the fixed times.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.ProcessLaw
open HazardSums WeightedKernels CensoredData CensoredPicks PoissonTilt PoissonKernels SurvivalDraw KnownJumps

variable {J F Y : Type*} [MeasurableSpace Y]

/-- The law of the random measure with independent marks of laws B j at the fixed times τ j and an independent Poisson process with intensity ν. -/
def processLaw (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] : Measure (Measure (ℝ × Y)) :=
  ((Measure.infinitePi B).prod (PoissonProcess.law ν)).map fun q => jumps τ q.1+q.2

theorem measurable_process [Countable J] (τ : J → ℝ) : Measurable fun q : (J → Y) × Measure (ℝ × Y) => jumps τ q.1+q.2 := ((measurable_jumps τ).comp measurable_fst).add measurable_snd

instance (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] : SFinite (processLaw τ B ν) := by unfold processLaw; infer_instance

theorem isProbabilityMeasure_processLaw [Countable J] (τ : J → ℝ) (B : J → Measure Y)
    [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] :
      IsProbabilityMeasure (processLaw τ B ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_process τ).aemeasurable).mpr inferInstance

theorem lintegral_process [Countable J] (τ : J → ℝ) (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (ν : Measure (ℝ × Y)) [SFinite ν] {f : Measure (ℝ × Y) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ N, f N ∂processLaw τ B ν = ∫⁻ s, ∫⁻ N, f (jumps τ s+N) ∂PoissonProcess.law ν ∂Measure.infinitePi B := by
  rw [processLaw,lintegral_map hf (measurable_process τ)]
  exact lintegral_prod _ (hf.comp (measurable_process τ)).aemeasurable

/-- A product law over a sum of index sets is the joint law of two independent families. -/
theorem map_elim_fst_eq_infinitePi_elim (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)]
    (D : F → Measure Y) [∀ i, IsProbabilityMeasure (D i)]
      [∀ k, IsProbabilityMeasure (Sum.elim B D k)] :
    ((Measure.infinitePi B).prod (Measure.infinitePi D)).map (fun q => (Sum.elim q.1 q.2 : J ⊕ F → Y)) = Measure.infinitePi (Sum.elim B D) := by
  have hm : Measurable fun q : (J → Y) × (F → Y) => (Sum.elim q.1 q.2 : J ⊕ F → Y) := by
    refine Measurable.of_eval fun k => ?_
    cases k with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  have h₁ : (fun q : (J → Y) × (F → Y) => (Sum.elim q.1 q.2 : J ⊕ F → Y)) ⁻¹' Set.pi (S : Set (J ⊕ F)) t = Set.pi (S.toLeft : Set J) (fun j => t (Sum.inl j)) ×ˢ Set.pi (S.toRight : Set F) (fun i => t (Sum.inr i)) := by
    ext q
    simp only [mem_preimage,mem_prod,Set.mem_pi,Finset.mem_coe,Finset.mem_toLeft,Finset.mem_toRight,Sum.forall,Sum.elim_inl,Sum.elim_inr]
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun k hk => ht k (Finset.mem_coe.mp hk)),h₁,Measure.prod_prod,
    Measure.infinitePi_pi _ fun j hj => ht _ (Finset.mem_toLeft.mp hj),Measure.infinitePi_pi _ fun i hi => ht _ (Finset.mem_toRight.mp hi)]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := S)]
  rw [Finset.prod_disjSum]
  rfl

/-- The jumps over a sum of index sets. -/
theorem jumps_sum [Countable J] [Countable F] (τ : J → ℝ) (σ : F → ℝ) (s : J → Y) (u : F → Y) : jumps (Sum.elim τ σ) (Sum.elim s u) = jumps τ s+jumps σ u := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_add_measure,lintegral_jumps _ _ hf,lintegral_jumps _ _ hf,lintegral_jumps _ _ hf]
  exact (HasSum.sum CompleteLattice.summable.hasSum CompleteLattice.summable.hasSum).tsum_eq

/-- The addition of independent fixed jumps. -/
theorem lintegral_processLaw_eq_lintegral_infinitePi [Countable J] [Countable F] (τ : J → ℝ)
    (B : J → Measure Y) [∀ j, IsProbabilityMeasure (B j)] (σ : F → ℝ) (D : F → Measure Y)
      [∀ i, IsProbabilityMeasure (D i)] [∀ k, IsProbabilityMeasure (Sum.elim B D k)]
        (ν : Measure (ℝ × Y)) [SFinite ν] {f : Measure (ℝ × Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ N, f N ∂processLaw (Sum.elim τ σ) (Sum.elim B D) ν = ∫⁻ s, ∫⁻ u, ∫⁻ N, f (jumps τ s+jumps σ u+N) ∂PoissonProcess.law ν ∂Measure.infinitePi D ∂Measure.infinitePi B := by
  have m₁ : Measurable fun s : J ⊕ F → Y => ∫⁻ N, f (jumps (Sum.elim τ σ) s+N) ∂PoissonProcess.law ν := (hf.comp (measurable_process (Sum.elim τ σ))).lintegral_prod_right'
  have hm : Measurable fun q : (J → Y) × (F → Y) => (Sum.elim q.1 q.2 : J ⊕ F → Y) := by
    refine Measurable.of_eval fun k => ?_
    cases k with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  have m₂ : Measurable fun q : (J → Y) × (F → Y) => ∫⁻ N, f (jumps (Sum.elim τ σ) (Sum.elim q.1 q.2)+N) ∂PoissonProcess.law ν := m₁.comp hm
  rw [lintegral_process _ _ _ hf,← map_elim_fst_eq_infinitePi_elim B D,lintegral_map m₁ hm,
      lintegral_prod _ m₂.aemeasurable]
  simp only [jumps_sum]

end NonparametricBayes.ProcessLaw

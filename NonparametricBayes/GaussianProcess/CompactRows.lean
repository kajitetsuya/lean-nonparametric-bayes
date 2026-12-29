/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ResampleCoordinate
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating continuous statistics of bounded iid rows
Rosa, arXiv:2512.20503v1, Theorem 2. A common compact envelope is enough to supply
integrability of the scalar trace polynomials. The row space
may differ from the observation space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

variable {X T : Type*} [MeasurableSpace X] [TopologicalSpace T] [MeasurableSpace T]
    [SecondCountableTopology T] [BorelSpace T] {P : Measure X} [IsProbabilityMeasure P]
    {K : Set T} {f : X → T} {n : ℕ}

def rows (f : X → T) (x : Fin n → X) : Fin n → T := f ∘ x

/-- The law of `n` independent draws from `P`. -/
def sample (P : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

theorem isProbabilityMeasure_sample (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (sample P n) := by unfold sample;infer_instance

attribute [local instance] isProbabilityMeasure_sample

omit [SecondCountableTopology T] in
theorem integrable_compact_stat (hK : IsCompact K) (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ∈ K)
    {g : T → ℝ} (hg : Continuous g) : Integrable (fun x => g (f x)) P := by
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const c).mono' (hg.measurable.comp hf).aestronglyMeasurable
    (hb.mono fun x hx => hc _ hx)

omit [TopologicalSpace T] [MeasurableSpace T] [SecondCountableTopology T] [BorelSpace T] in
theorem sample_mem (hb : ∀ᵐ x ∂P, f x ∈ K) :
    ∀ᵐ x ∂sample P n, rows f x ∈ Set.pi univ (fun _ => K) := by
  have he (i : Fin n) : ∀ᵐ x ∂sample P n, f (x i) ∈ K :=
    (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hb
  exact (ae_all_iff.mpr he).mono fun _ h i _ => h i

omit [TopologicalSpace T] [SecondCountableTopology T] [BorelSpace T] in
theorem rows_measurable (hf : Measurable f) :
    Measurable (rows (n := n) f) :=
  Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))

theorem sample_integrable (hK : IsCompact K) (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ∈ K)
    {g : (Fin n → T) → ℝ} (hg : Continuous g) :
    Integrable (fun x => g (rows f x)) (sample P n) :=
  integrable_compact_stat (isCompact_univ_pi (fun _ => hK)) (rows_measurable hf) (sample_mem hb) hg

theorem augmented_integrable (hK : IsCompact K) (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ∈ K)
    {g : (Fin n → T) × T → ℝ} (hg : Continuous g) :
    Integrable (fun x => g (rows f x.1,f x.2)) ((sample P n).prod P) := by
  refine integrable_compact_stat (f := fun x : (Fin n → X) × X => (rows f x.1,f x.2))
    ((isCompact_univ_pi (fun _ => hK)).prod hK)
    (((rows_measurable hf).comp measurable_fst).prodMk (hf.comp measurable_snd)) ?_ hg
  have hu : MeasurePreserving Prod.fst ((sample P n).prod P) (sample P n) :=
    measurePreserving_fst
  have hv : MeasurePreserving Prod.snd ((sample P n).prod P) P :=
    measurePreserving_snd
  exact (hu.quasiMeasurePreserving.ae (sample_mem hb)).and (hv.quasiMeasurePreserving.ae hb)

end NonparametricBayes.EmpiricalGram

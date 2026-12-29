/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ProjectedLikelihood
public import NonparametricBayes.Series.CoordinateKernel
public import NonparametricBayes.Contraction.LogLaw

/-! # Predictive factors for sequential observations
GV (2017), Theorem 10.24, p. 300. Prefix projections
generate the full path sigma algebra even when the coordinate
space is not countably generated.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

theorem measurable_prefixSample (X : Type*) [MeasurableSpace X] (n : ℕ) :
    Measurable (prefixSample (X := X) n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

def prefixFiltration (X : Type*) [MeasurableSpace X] :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ => X)) where
  seq n := MeasurableSpace.pi.comap (prefixSample n)
  le' n := (measurable_prefixSample X n).comap_le
  mono' := by
    intro m n h
    rintro s ⟨t,ht,rfl⟩
    let g := fun z : Fin n → X => fun i : Fin m => z (Fin.castLE h i)
    have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    exact ⟨g ⁻¹' t,hg ht,rfl⟩

theorem iSup_seq_prefixFiltration_eq_pi (X : Type*) [MeasurableSpace X] :
    (⨆ n, prefixFiltration X n) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => (prefixFiltration X).le n) ?_
  refine le_trans pi_eq_generateFrom_projections.le (generateFrom_le ?_)
  rintro _ ⟨i,s,hs,rfl⟩
  apply (le_iSup (prefixFiltration X) (i+1))
  let j : Fin (i+1) := ⟨i,Nat.lt_succ_self i⟩
  exact ⟨Function.eval j ⁻¹' s,measurable_pi_apply j hs,rfl⟩

def iidMixture (q : Kernel Θ X) [IsMarkovKernel q] (p : Measure Θ) :=
  independentKernel (fun _ : ℕ => q) ∘ₘ p

theorem isProbabilityMeasure_iidMixture (q : Kernel Θ X) [IsMarkovKernel q]
    (p : Measure Θ) [IsProbabilityMeasure p] : IsProbabilityMeasure (iidMixture q p) := by
  unfold iidMixture
  infer_instance

theorem iidMixture_prefix_eq (q : Kernel Θ X) [IsMarkovKernel q] (p : Measure Θ) (n : ℕ) :
    (iidMixture q p).map (prefixSample n) =
      p.bind (fun θ => sampleLaw (q θ) n) := by
  unfold iidMixture
  rw [Measure.map_bind (independentKernel (fun _ : ℕ => q)).aemeasurable
    (measurable_prefixSample X n).aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ fun θ => (measurePreserving_prefix (q θ) n).map_eq)

def pointFactor (P : Measure X) (q : Kernel Θ X) (p : Measure Θ) (n : ℕ) :=
  bayesFactor (sampleLaw P n) (p.bind (fun θ => sampleLaw (q θ) n))

theorem tendsto_pointFactor_dichotomy (P : Measure X) [IsProbabilityMeasure P]
    (q : Kernel Θ X) [IsMarkovKernel q] (p : Measure Θ) [IsProbabilityMeasure p]
    (h : Measure.infinitePi (fun _ : ℕ => P) ⟂ₘ iidMixture q p) :
    (∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => pointFactor P q p n (prefixSample n z)) atTop (𝓝 ∞)) ∧
    (∀ᵐ z ∂iidMixture q p,
      Tendsto (fun n => pointFactor P q p n (prefixSample n z)) atTop (𝓝 0)) := by
  have := isProbabilityMeasure_iidMixture q p
  have ht := tendsto_bayesFactor_singular h (measurable_prefixSample X)
    (F := prefixFiltration X) (fun _ => rfl) (iSup_seq_prefixFiltration_eq_pi X)
  have hp (n) : (Measure.infinitePi (fun _ : ℕ => P)).map (prefixSample n) = sampleLaw P n :=
    (measurePreserving_prefix P n).map_eq
  simp_rw [hp,iidMixture_prefix_eq] at ht
  exact ht

end NonparametricBayes

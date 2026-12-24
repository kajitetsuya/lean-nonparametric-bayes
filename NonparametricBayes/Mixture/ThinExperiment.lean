/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LocationDensity
public import NonparametricBayes.Mixture.MixturePriorFailure
public import NonparametricBayes.Posterior.FiniteExperiment
public import NonparametricBayes.GaussianProcess.RandomNormal
public import NonparametricBayes.Posterior.DominatedBayes
public import NonparametricBayes.Mixture.SigmaProduct

/-! # A measurable sampling experiment and actual posterior kernels
GV (2017), Theorem 9.9, p. 241. Joint domination gives a
disintegration for every sample size, independently of the
lower-rate argument for arbitrary versions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

/-- A mixing law together with a variance parameter. -/
abbrev MixingPair := ProbabilityMeasure ℝ × ℝ

def mixingProjection : Kernel MixingPair ℝ where
  toFun θ := θ.1
  measurable' := measurable_subtypeVal.comp measurable_fst

theorem mixingProjection_markov : IsMarkovKernel mixingProjection :=
  ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (θ.1 : Measure ℝ))⟩

def thinNoise : Kernel MixingPair ℝ :=
  normalKernel (f := fun _ => 0) measurable_const (measurable_positiveVariance.comp measurable_snd)

theorem thinNoise_markov : IsMarkovKernel thinNoise := by
  unfold thinNoise
  infer_instance

attribute [local instance] thinProduct_probability thinModel_probability
  thinNoise_markov mixingProjection_markov

def thinSampling : Kernel MixingPair ℝ :=
  (mixingProjection ×ₖ thinNoise).map (fun z => z.1+z.2)

theorem thinSampling_eq (θ : MixingPair) : thinSampling θ = thinModel θ := by
  rw [thinSampling,Kernel.map_apply _ (by fun_prop),Kernel.prod_apply]
  rfl

theorem thinSampling_markov : IsMarkovKernel thinSampling :=
  ⟨fun θ => by rw [thinSampling_eq];infer_instance⟩

attribute [local instance] thinSampling_markov

/-- The sampling kernel of `n` independent draws from the normal mixture. -/
def thinExperiment (n : ℕ) : Kernel MixingPair (Fin n → ℝ) :=
  finiteExperiment (fun _ => thinSampling)

theorem thinExperiment_markov (n : ℕ) : IsMarkovKernel (thinExperiment n) := by
  unfold thinExperiment
  infer_instance

attribute [local instance] thinExperiment_markov

theorem thinExperiment_eq (n : ℕ) (θ : MixingPair) :
    thinExperiment n θ = sampleLaw (thinModel θ) n := by
  rw [thinExperiment,finiteExperiment_apply]
  simp only [thinSampling_eq,sampleLaw]

theorem thinModel_ac (θ : MixingPair) : thinModel θ ≪ volume := by
  rw [thinModel,normalLocation_density _ (positiveVariance_pos _)]
  exact withDensity_absolutelyContinuous _ _

theorem exists_thin_posterior (n : ℕ) :
    ∃ R : Kernel (Fin n → ℝ) MixingPair,
      ∃ _ : IsMarkovKernel R, IsPosterior thinProduct (thinExperiment n) R := by
  let M := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
  obtain ⟨w,hw,he⟩ := exists_joint_density (thinExperiment n) M
  have hd (θ : MixingPair) : thinExperiment n θ ≪ M := by
    rw [thinExperiment_eq]
    exact ac_pi_sigma (fun _ => thinModel_ac θ)
  exact ⟨updateKernel thinProduct w hw (Kernel.const _ thinProduct),inferInstance,
    isPosterior_updateKernel hw (ae_of_all _ fun θ => he θ (hd θ)) _⟩

end NonparametricBayes

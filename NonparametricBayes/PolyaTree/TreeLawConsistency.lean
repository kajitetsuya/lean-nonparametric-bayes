/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeConsistency
public import NonparametricBayes.Dirichlet.SamplePosterior
public import NonparametricBayes.PolyaTree.CountableLaws

/-! # Posterior TV consistency for every law-level version
GV (2017), Theorem 7.16, pp. 175–176.
The posterior takes values on measures. Positive probability of
a single full-measure set of prior draws gives domination of
each finite true sample law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

/-- The symmetric binary tree prior, as a law on probability measures. -/
abbrev binaryLawPrior (a : ℕ → ℝ≥0) :=
  (symmetricTreePrior Bool a).map (treeLawMap Bool)

theorem isProbabilityMeasure_binaryLawPrior (a : ℕ → ℝ≥0) :
    IsProbabilityMeasure (binaryLawPrior a) := by
  constructor
  rw [binaryLawPrior,Measure.map_apply measurable_treeLawMap MeasurableSet.univ,
    preimage_univ,measure_univ]

def treeLawPosterior (a : ℕ → ℝ≥0) (n : ℕ) :=
  (updatedTree (symmetricShapes a) n).map (treeLawMap Bool)

instance isMarkovKernel_treeLawPosterior (a : ℕ → ℝ≥0) (n : ℕ) :
    IsMarkovKernel (treeLawPosterior a n) :=
  Kernel.IsMarkovKernel.map _ measurable_treeLawMap

variable {a : ℕ → ℝ≥0} {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

theorem treeLawPosterior_isPosterior (ha : ∀ i, 0 < a i) (n : ℕ) :
    IsPosterior (binaryLawPrior a) (sampleIID (ℕ → Bool) n) (treeLawPosterior a n) := by
  have h := updatedTree_isPosterior (a := symmetricShapes a) (fun l _ => ha _) n
  exact h.map_parameter measurable_treeLawMap (L := sampleIID (ℕ → Bool) n) (fun _ => rfl)

theorem absolutelyContinuous_treeLaw_predictive_domination (ha : ∀ i, 0 < a i)
    (hs : Summable (fun i => (a i:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool) (n : ℕ) :
    sampleLaw P n ≪ sampleIID (ℕ → Bool) n ∘ₘ binaryLawPrior a := by
  have he : sampleIID (ℕ → Bool) n ∘ₘ binaryLawPrior a =
      binaryTreeExperiment n ∘ₘ symmetricTreePrior Bool a := by
    ext s h
    rw [Measure.bind_apply h (sampleIID (ℕ → Bool) n).aemeasurable, binaryLawPrior,
      lintegral_map ((sampleIID (ℕ → Bool) n).measurable_coe h) measurable_treeLawMap,
      Measure.bind_apply h (binaryTreeExperiment n).aemeasurable]
    rfl
  rw [he]
  exact absolutelyContinuous_tree_predictive_domination ha hs hp n

theorem binary_tree_consistency (ha : ∀ i, 0 < a i)
    (hs : Summable (fun i => (a i:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool)
    {R : ∀ n, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))}
    [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (binaryLawPrior a) (sampleIID (ℕ → Bool) n) (R n)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n x)
        {q : ProbabilityMeasure (ℕ → Bool) | ε ≤ tvDist P (q : Measure (ℕ → Bool))})
        atTop (𝓝 0) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  have he : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      ∀ n, R n (prefixSample n x) = treeLawPosterior a n (prefixSample n x) := by
    refine ae_all_iff.mpr fun n => ?_
    exact (measurePreserving_prefix P n).quasiMeasurePreserving.ae
      ((hR n).ae_eq (treeLawPosterior_isPosterior ha n)
        (absolutelyContinuous_treeLaw_predictive_domination ha hs hp n))
  filter_upwards [he,ae_tendsto_updatedTree_strong_variation ha hs hp] with x hx hu
  intro ε hε
  refine (hu ε hε).congr fun n => ?_
  rw [hx n,treeLawPosterior,Kernel.map_apply' _ measurable_treeLawMap _
    (measurableSet_le measurable_const (measurable_tv_law P))]
  rfl

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PosteriorCoding
public import NonparametricBayes.PolyaTree.TreeLawConsistency

/-! # Strong TV consistency under canonical binary coding
GV (2017), Theorem 7.16, pp. 175–176. A supplied prior on
laws has the prescribed distribution of coded trees. The base
maps to uniform paths, and the coding generates the σ-field.
The conclusion holds for every target density at every fixed
sequence of posterior versions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology NNReal
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X]
    {μ P : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π]
    {a : ℕ → ℝ≥0} {code : X → ℕ → Bool}

omit [IsProbabilityMeasure μ] in
theorem polyaTree_consistency (ha : ∀ j, 0 < a j)
    (hs : Summable (fun i => (a i:ℝ)⁻¹))
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool)
    (hπ : π.map (fun q => ProbabilityMeasure.map q code) = binaryLawPrior a)
    (hp : P ≪ μ)
    {R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID X n) (R n)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => R n (prefixSample n x)
        {q : ProbabilityMeasure X | ε ≤ tvDist P (q : Measure X)}) atTop (𝓝 0) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  let f := fun q : ProbabilityMeasure X => q.map code
  have hf : Measurable f := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe
      (fun q : ProbabilityMeasure X => (q : Measure X).map code) ?_)
    intro s h
    simp_rw [Measure.map_apply hc h]
    exact (sampleOnce X).measurable_coe (hc h)
  let T := P.map code
  have ht : IsProbabilityMeasure T := ⟨by
    unfold T
    rw [Measure.map_apply hc MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hd : T ≪ uniformPaths Bool := by rw [← hμ];exact hp.map hc
  let E := fun n (y : Fin n → X) (i : Fin n) => code (y i)
  have he (n) : Measurable (E n) := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have heq : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ n,
      (R n (prefixSample n x)).map f = treeLawPosterior a n (E n (prefixSample n x)) := by
    refine ae_all_iff.mpr fun n => ?_
    have hw : IsPosterior (π.map f) (sampleIID (ℕ → Bool) n) (treeLawPosterior a n) := by
      have hh := treeLawPosterior_isPosterior ha n
      unfold IsPosterior at hh ⊢
      rw [show π.map f = _ from hπ]
      exact hh
    have hq (q : ProbabilityMeasure X) :
        (sampleIID X n q).map (E n) = sampleIID (ℕ → Bool) n (f q) :=
      Measure.pi_map_pi (μ := fun _ : Fin n => (q : Measure X)) (f := fun _ => code)
        (fun _ => hc.aemeasurable)
    have hu : (sampleLaw P n).map (E n) ≪ sampleIID (ℕ → Bool) n ∘ₘ π.map f := by
      rw [show π.map f = _ from hπ]
      have hv : (sampleLaw P n).map (E n) = sampleLaw T n :=
        Measure.pi_map_pi (μ := fun _ : Fin n => P) (f := fun _ => code) (fun _ => hc.aemeasurable)
      rw [hv]
      exact absolutelyContinuous_treeLaw_predictive_domination ha hs hd n
    exact (measurePreserving_prefix P n).quasiMeasurePreserving.ae
      (posterior_generating_map hf (he n) (generating_map_product_eq hc hg _) hq (hR n) hw hu)
  let c := fun (x : ℕ → X) (i : ℕ) => code (x i)
  have hcm : Measurable c := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hct : (Measure.infinitePi (fun _ : ℕ => P)).map c = Measure.infinitePi (fun _ : ℕ => T) :=
    Measure.infinitePi_map_pi _ (f := fun _ => code) (fun _ => hc)
  have hn := binary_tree_consistency ha hs hd (treeLawPosterior_isPosterior ha)
  rw [← hct] at hn
  filter_upwards [heq,ae_of_ae_map hcm.aemeasurable hn] with x hx hu
  intro ε hε
  let A := {q : ProbabilityMeasure (ℕ → Bool) | ε ≤ tvDist T (q : Measure (ℕ → Bool))}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_tv_law T)
  have hB : {q : ProbabilityMeasure X | ε ≤ tvDist P (q : Measure X)} = f ⁻¹' A := by
    ext q
    change ε ≤ tvDist P (q : Measure X) ↔
      ε ≤ tvDist (P.map code) ((q : Measure X).map code)
    rw [tvDist_generating_map hc hg]
  refine (hu ε hε).congr fun n => ?_
  rw [hB,← Measure.map_apply hf hA,hx n]
  rfl

end NonparametricBayes

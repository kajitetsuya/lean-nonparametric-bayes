/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeDensityRate
public import NonparametricBayes.PolyaTree.PosteriorCoding
public import NonparametricBayes.PolyaTree.CodedTree

/-! # Averaged posterior density events under a generating code
Castillo (2017), Theorem 1, p. 2078. Transfer from binary
paths to any realization with the same coded law. All density
comparisons below are modulo reference-null sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X]
    {μ P : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π]
    {a : ℕ → ℝ≥0} {code : X → ℕ → Bool} {n : ℕ}

/-- The pushforward of a probability measure under a binary code. -/
def lawCode (code : X → ℕ → Bool) (q : ProbabilityMeasure X) := q.map code

theorem measurable_lawCode (hc : Measurable code) : Measurable (lawCode code) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe
    (fun q : ProbabilityMeasure X => (q : Measure X).map code) ?_)
  intro s h
  simp_rw [Measure.map_apply hc h]
  exact (sampleOnce X).measurable_coe (hc h)

omit [IsProbabilityMeasure μ] in
theorem map_lawCode_eq_map_treeLawMap (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool)
    (hπ : π.map (lawCode code) = binaryLawPrior a) (hp : P ≪ μ)
    {R : Kernel (Fin n → X) (ProbabilityMeasure X)} [IsMarkovKernel R]
    (hR : IsPosterior π (sampleIID X n) R) :
    (R ∘ₘ sampleLaw P n).map (lawCode code) =
      (averagedTree (P.map code) a n).map (treeLawMap Bool) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  let T := P.map code
  have ht : IsProbabilityMeasure T := ⟨by
    unfold T
    rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hd : T ≪ uniformPaths Bool := by rw [← hμ];exact hp.map hc
  let E := fun (y : Fin n → X) (i : Fin n) => code (y i)
  have he : Measurable E := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hw : IsPosterior (π.map (lawCode code)) (sampleIID (ℕ → Bool) n)
      (treeLawPosterior a n) := by
    have hh := treeLawPosterior_isPosterior ha n
    unfold IsPosterior at hh ⊢
    rw [hπ]
    exact hh
  have hq (q : ProbabilityMeasure X) :
      (sampleIID X n q).map E = sampleIID (ℕ → Bool) n (lawCode code q) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => (q : Measure X)) (f := fun _ => code)
      (fun _ => hc.aemeasurable)
  have hv : (sampleLaw P n).map E = sampleLaw T n :=
    Measure.pi_map_pi (μ := fun _ : Fin n => P) (f := fun _ => code) (fun _ => hc.aemeasurable)
  have hu : (sampleLaw P n).map E ≪ sampleIID (ℕ → Bool) n ∘ₘ π.map (lawCode code) := by
    rw [hπ,hv]
    exact absolutelyContinuous_treeLaw_predictive_domination ha hs hd n
  have hy := posterior_generating_map (measurable_lawCode hc) he
    (generating_map_product_eq hc hg _) hq hR hw hu
  rw [← bind_sampleLaw_eq_map_treeLawMap ha hs hd (treeLawPosterior_isPosterior ha n)]
  change (Measure.bind (sampleLaw P n) R).map (lawCode code) =
    Measure.bind (sampleLaw T n) (treeLawPosterior a n)
  rw [Measure.map_bind R.aemeasurable (measurable_lawCode hc).aemeasurable,← hv,
    Measure.bind_map he.aemeasurable (treeLawPosterior a n).aemeasurable]
  exact Measure.bind_congr_right hy

theorem densityClose_coded_event (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hp : P ≪ μ) {Q : Measure X} [IsProbabilityMeasure Q] (hq : Q ≪ μ)
    {δ : ℝ} (h : DensityClose (μ.map code) (P.map code) (Q.map code) δ) :
    DensityClose μ P Q δ := by
  filter_upwards [rnDeriv_generating_map_ae_eq hc hg hp,rnDeriv_generating_map_ae_eq hc hg hq,
    ae_of_ae_map hc.aemeasurable h] with x hx hy hz
  rw [hx,hy]
  exact hz

end NonparametricBayes

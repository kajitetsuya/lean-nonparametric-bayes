/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PosteriorFields

/-! # Invariance under generating binary codes
Castillo (2017), Theorem 3, pp. 2080–2081. The pushforward
of any posterior version agrees almost surely with the tree
posterior under the sampling law, regardless of the version
chosen on predictive null sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] {code : X → ℕ → Bool}
    {P : Measure X} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0} {n : ℕ}
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π]

def sampleCode (code : X → ℕ → Bool) (n : ℕ) (x : Fin n → X) (i : Fin n) := code (x i)

theorem measurePreserving_sampleCode (P : Measure X) [IsProbabilityMeasure P] (hc : Measurable code)
    (n : ℕ) :
    MeasurePreserving (sampleCode code n) (sampleLaw P n) (sampleLaw (P.map code) n) :=
  ⟨Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _),
    Measure.pi_map_pi (μ := fun _ : Fin n => P) (f := fun _ => code)
      (fun _ => hc.aemeasurable)⟩

theorem coded_posterior_eq (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hπ : π.map (lawCode code) = binaryLawPrior a) (hp : P.map code ≪ uniformPaths Bool)
    {R : Kernel (Fin n → X) (ProbabilityMeasure X)} [IsMarkovKernel R]
    (hR : IsPosterior π (sampleIID X n) R) :
    ∀ᵐ x ∂sampleLaw P n, (R x).map (lawCode code) =
      treeLawPosterior a n (sampleCode code n x) := by
  have := probabilityLaw_countablyGenerated (ℕ → Bool)
  have ht : IsProbabilityMeasure (P.map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hw : IsPosterior (π.map (lawCode code)) (sampleIID (ℕ → Bool) n)
      (treeLawPosterior a n) := by
    have hh := treeLawPosterior_isPosterior ha n
    unfold IsPosterior at hh ⊢
    rw [hπ]
    exact hh
  have hq (q : ProbabilityMeasure X) :
      (sampleIID X n q).map (sampleCode code n) = sampleIID (ℕ → Bool) n (lawCode code q) :=
    (measurePreserving_sampleCode (q : Measure X) hc n).map_eq
  have hu : (sampleLaw P n).map (sampleCode code n) ≪
      sampleIID (ℕ → Bool) n ∘ₘ π.map (lawCode code) := by
    rw [hπ,(measurePreserving_sampleCode P hc n).map_eq]
    exact absolutelyContinuous_treeLaw_predictive_domination ha hs hp n
  exact posterior_generating_map (measurable_lawCode hc)
      (measurePreserving_sampleCode P hc n).measurable
    (generating_map_product_eq hc hg _) hq hR hw hu

/-- The posterior fluctuation field, read through a binary code and centered at the posterior
mean, converges to the Haar field of the bridge in the space weighted by `w`, in outer
probability. -/
def CodedMultiscale (P : Measure X) (code : X → ℕ → Bool)
    (R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)) (w : List Bool → ℝ) :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n => sampleLaw P n
    {x | fieldSeparated (P.map code) w δ n ((R n x).map (lawCode code))}) atTop (𝓝 0)

theorem coded_multiscale {b d c C : ℝ} (h : ProcessRegular (P.map code) a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hπ : π.map (lawCode code) = binaryLawPrior a)
    {R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior π (sampleIID X n) (R n))
    {w : List Bool → ℝ} (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope) :
    CodedMultiscale P code R w := by
  have ht : IsProbabilityMeasure (P.map code) :=
    ⟨by rw [Measure.map_apply hm .univ,preimage_univ,measure_univ]⟩
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.tendsto_measure_sampleLaw_multiscaleFailure hb hd hc hC hw hr hδ)
      (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := coded_posterior_eq (h.positive_shape hc) (h.summable hd hc) hm hg hπ
    (h.absolutelyContinuous_uniformPaths hb hC) (hR n)
  have hf := measurePreserving_sampleCode P hm n
  have hy := hf.quasiMeasurePreserving.ae (h.support_laws hb hd hc hC hw hr hn).1
  rw [← hf.map_eq]
  refine (measure_mono_ae ?_).trans (Measure.le_map_apply hf.measurable.aemeasurable _)
  filter_upwards [he,hy] with x hx hx' hs
  rw [hx] at hs
  exact fieldSeparated_tree_mem_multiscaleFailure hw hx' hs

end NonparametricBayes

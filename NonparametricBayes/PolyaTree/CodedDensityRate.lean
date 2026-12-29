/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CodedRegularity
public import NonparametricBayes.PolyaTree.CodedSupremum

/-! # Uniform posterior contraction under a generating code
Castillo (2017), Theorem 1, p. 2078. The object being
averaged is the posterior mass of a reference-almost-everywhere
density bound. The result is insensitive to the chosen versions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

def densitySupBall {X : Type*} [MeasurableSpace X] (μ P : Measure X) (δ : ℝ) :=
  {q : ProbabilityMeasure X | DensityClose μ P (q : Measure X) δ}

def DensityPosteriorRate {X : Type*} [MeasurableSpace X] (μ P : Measure X)
    (R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)) (r : ℕ → ℝ) : Prop :=
  ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun n => ∫⁻ y, R n y (densitySupBall μ P (M n*r n)) ∂sampleLaw P n) atTop (𝓝 1)

variable {X : Type*} [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ P : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {π : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure π]
    {a : ℕ → ℝ≥0} {code : X → ℕ → Bool}
    {R : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (R n)]

theorem densityPosteriorRate_coded_sup (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool) (hπ : π.map (lawCode code) = binaryLawPrior a)
    (hp : P ≪ μ) (hR : ∀ n, IsPosterior π (sampleIID X n) (R n))
    {r : ℕ → ℝ} (h : SupPosteriorRate (P.map code) (treeLawPosterior a) r) :
    DensityPosteriorRate μ P R r := by
  have ht : IsProbabilityMeasure (P.map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hd : P.map code ≪ uniformPaths Bool := by rw [← hμ]; exact hp.map hc
  have hf := measurable_lawCode hc
  intro M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h M hM) tendsto_const_nhds ?_ ?_
  · intro n
    let A := pathSupBall (P.map code) (M n*r n)
    let B := densitySupBall μ P (M n*r n)
    let ν := R n ∘ₘ sampleLaw P n
    have hA : MeasurableSet A := measurableSet_pathSupBall _ _
    have hB : MeasurableSet B := measurableSet_densityClose μ P (sampleOnce X) _
    have he := map_lawCode_eq_map_treeLawMap ha hs hc hg hμ hπ hp (hR n)
    have hset : MeasurableSet {q : ProbabilityMeasure (ℕ → Bool) |
        (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool} :=
      (sampleOnce _).measurableSet_absolutelyContinuous (Kernel.const _ (uniformPaths Bool))
    have hl : ∀ᵐ q : ProbabilityMeasure (ℕ → Bool) ∂ν.map (lawCode code), (q : Measure (ℕ → Bool)) ≪ uniformPaths Bool := by
      unfold ν
      rw [he]
      exact (ae_map_iff measurable_treeLawMap.aemeasurable hset).mpr
        ((absolutelyContinuous_averagedTree ha hs hd n).ae_le
          (ae_absolutelyContinuous_symmetricTree Bool ha hs))
    change (∫⁻ y, treeLawPosterior a n y A ∂sampleLaw (P.map code) n) ≤
      ∫⁻ y, R n y B ∂sampleLaw P n
    rw [← Measure.bind_apply hA (treeLawPosterior a n).aemeasurable,
      ← Measure.bind_apply hB (R n).aemeasurable]
    change (treeLawPosterior a n ∘ₘ sampleLaw (P.map code) n) A ≤ ν B
    rw [bind_sampleLaw_eq_map_treeLawMap ha hs hd (treeLawPosterior_isPosterior ha n),← he,
      Measure.map_apply hf hA]
    apply measure_mono_ae
    filter_upwards [ae_of_ae_map hf.aemeasurable hl] with q hq
    have hq' : (q : Measure X) ≪ μ := by
      apply absolutelyContinuous_of_generating_map hc hg
      rw [hμ]
      exact hq
    intro hx
    apply densityClose_coded_event hc hg hp hq'
    rw [hμ]
    exact hx
  intro n
  exact (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) fun _ => prob_le_one).trans (by simp)

theorem densityPosteriorRate_profileLaw {α c C H : ℝ} (ha : 0 < α) (hc : 0 < c) (hC : 0 ≤ C)
    (hcode : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool)
    (hπ : π.map (lawCode code) = binaryLawPrior (castilloShape α))
    {f : X → ℝ} (hf : IsUnitDensity μ f) (hb : ∀ x, f x ∈ Icc c C)
    (ho : ∀ l, ∀ x ∈ code ⁻¹' binaryCell l, ∀ y ∈ code ⁻¹' binaryCell l,
      |f y-f x| ≤ H*((2:ℝ)^(-α))^l.length)
    (hR : ∀ n, IsPosterior π (sampleIID X n) (R n)) :
    DensityPosteriorRate μ (profileLaw μ f) R (holderSupRate α) := by
  have hi := hf.isProbabilityMeasure_profileLaw
  have hp : profileLaw μ f ≪ μ := withDensity_absolutelyContinuous _ _
  have ht : IsProbabilityMeasure ((profileLaw μ f).map code) :=
    ⟨by rw [Measure.map_apply hcode .univ,preimage_univ,measure_univ]⟩
  refine densityPosteriorRate_coded_sup (castilloShape_pos α) (summable_castilloShape ha) hcode hg
      hμ hπ hp hR ?_
  have hd : (profileLaw μ f).map code ≪ uniformPaths Bool := by rw [← hμ];exact hp.map hcode
  exact supPosteriorRate_holderSupRate ha hc (hC.trans (le_max_left _ _)) hd
    (hf.regularPathTruth_map_profileLaw hcode hμ hc hb ho)
      (treeLawPosterior_isPosterior (castilloShape_pos α))

end NonparametricBayes

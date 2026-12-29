/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ClusterSum
public import NonparametricBayes.Posterior.Mixtures
public import NonparametricBayes.Posterior.PredictiveDomain
public import NonparametricBayes.DirichletLimit.PosteriorCenter

/-! # Posterior expectation in a dominated Dirichlet mixture
GV (2017), (5.2)–(5.3) and Proposition 5.2, pp. 102–104.
The marginal data space is arbitrary. A likelihood factor can
depend on the entire data vector. Keep the product structure
only with respect to the latent labels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {α : Measure X} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    {n : ℕ}

def clusterMean (α : Measure X) (f : Fin n → X → ℝ≥0∞) (g : X → ℝ≥0∞) :=
  clusterSum α (n+1) (Fin.cons g f) / ((α univ+n) * clusterSum α n f)

theorem IsDirichletProcess.mixture_mean_real_eq (h : IsDirichletProcess α D)
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hz : (∫⁻ p, dpProduct f p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure F] {g : X → ℝ} (hg : Measurable g)
    (hi : Integrable g (sampleOnce X ∘ₘ weightedUpdate D (dpProduct f) F)) :
    (∫ p, ∫ x, g x ∂(p : Measure X) ∂weightedUpdate D (dpProduct f) F) =
      (clusterMean α f (fun x => ENNReal.ofReal (g x))).toReal -
      (clusterMean α f (fun x => ENNReal.ofReal (-g x))).toReal := by
  rw [predictive_integral _ hi, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have he (k : X → ℝ≥0∞) (hk : Measurable k) :
      (∫⁻ x, k x ∂(sampleOnce X ∘ₘ weightedUpdate D (dpProduct f) F)) = clusterMean α f k := by
    rw [Measure.lintegral_bind (sampleOnce X).aemeasurable hk.aemeasurable]
    exact h.lintegral_weightedUpdate_eq_clusterSum hf hz F hk
  rw [he _ hg.ennreal_ofReal,he (fun x => ENNReal.ofReal (-g x)) hg.neg.ennreal_ofReal]

theorem dpProduct_posterior_ae [MeasurableSpace.CountableOrCountablyGenerated Y (ProbabilityMeasure X)]
    {ν : Measure Y} [SFinite ν]
    {L : Kernel (Fin n → X) Y} [IsMarkovKernel L]
    {f : Y → Fin n → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (fun z : Y × X => f z.1 i z.2))
    (hd : ∀ p, ∀ᵐ t ∂sampleIID X n p, L t = ν.withDensity (fun y => ∏ i, f y i (t i)))
    {R : Kernel Y (ProbabilityMeasure X)} [IsMarkovKernel R]
    (hR : IsPosterior D (L ∘ₖ sampleIID X n) R) :
    ∀ᵐ y ∂((L ∘ₖ sampleIID X n) ∘ₘ D),
      (∫⁻ p, dpProduct (f y) p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞ ∧
      R y = weightedUpdate D (dpProduct (f y)) (R y) := by
  let w := fun (y : Y) (t : Fin n → X) => ∏ i, f y i (t i)
  have hw : Measurable (Function.uncurry w) :=
    Finset.measurable_prod _ fun i _ =>
      (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have he (y : Y) : mixtureDensity (sampleIID X n) w y = dpProduct (f y) := by
    funext p
    exact lintegral_pi_prod (P := fun _ : Fin n => (p : Measure X)) (f := f y)
      (fun i => (hf i).comp measurable_prodMk_left)
  have hm := measurable_mixtureDensity (sampleIID X n) hw
  have hv := ae_predictive_evidence_good_mem_Ioo (π := D) hm
    (Filter.Eventually.of_forall (mixture_eq_withDensity (sampleIID X n) hw hd))
  have hu := hR.ae_eq (isPosterior_mixture D (sampleIID X n) hw hd R) Measure.AbsolutelyContinuous.rfl
  filter_upwards [hv,hu] with y hy hy'
  rw [← he y]
  exact ⟨hy,hy'⟩

end NonparametricBayes

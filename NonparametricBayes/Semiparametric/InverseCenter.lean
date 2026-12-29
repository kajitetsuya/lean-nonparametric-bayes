/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NoisePosterior
public import NonparametricBayes.Semiparametric.TransformMean

/-! # Centering at the posterior mean
Giordano and Kekkonen, arXiv:1811.04058v4, Corollary 3 and (2.9), PDF p. 5 and supplement pp. 33–34. The posterior mean is a Bochner integral in the Banach space of the prior. The estimator and the posterior mean are compared on the same data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open WhiteNoise FractionalPosterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear functional with representer `-A* A h`. -/
def functional (A : E →L[ℝ] Coord) (h : E) : StrongDual ℝ E := -((innerSL ℝ (A h)).comp A)

theorem functional_apply (A : E →L[ℝ] Coord) (h x : E) :
    functional A h x = -inner ℝ (A x) (A h) := by
  simp [functional,real_inner_comm]

/-- The efficient estimator, which is a linear functional of the observation. -/
def estimator (A : E →L[ℝ] Coord) (θ : E) (ε : ℝ) (h : E) (z : ℕ → ℝ) : ℝ :=
  functional A h θ-ε*linearSeries (A h) z

variable (A : E →L[ℝ] Coord) (θ : E) (ε : ℝ) (h : E)

theorem scaled_error_eq (hε : ε ≠ 0) (z : ℕ → ℝ) (x : E) :
    scaledError A θ ε h z x = (functional A h x-estimator A θ ε h z)/ε := by
  rw [scaledError,shiftAt,inner_smul_left,map_sub,inner_sub_left,estimator,functional_apply,
    functional_apply]
  simp only [conj_trivial]
  field_simp
  ring

theorem scaled_error_sub (z : ℕ → ℝ) (x y : E) :
    scaledError A θ ε h z x-scaledError A θ ε h z y = (functional A h x-functional A h y)/ε := by
  rw [scaledError,scaledError,shiftAt,shiftAt,inner_smul_left,inner_smul_left,map_sub,map_sub,
    inner_sub_left,inner_sub_left,functional_apply,functional_apply]
  simp only [conj_trivial]
  ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem scaledError_eq_integral_scaledError {Q : Measure E} [IsProbabilityMeasure Q]
    (hi : Integrable (fun x : E => x) Q)
    (z : ℕ → ℝ) : scaledError A θ ε h z (∫ x, x ∂Q) = ∫ x, scaledError A θ ε h z x ∂Q := by
  have h₁ (x : E) : scaledError A θ ε h z x =
      scaledError A θ ε h z 0+ε⁻¹*functional A h x := by
    have := scaled_error_sub A θ ε h z x 0
    rw [map_zero,sub_zero] at this
    rw [← div_eq_inv_mul,← this]
    ring
  rw [h₁,integral_congr_ae (ae_of_all _ h₁),integral_add (integrable_const _) (((functional A h).integrable_comp hi).const_mul _),
    integral_const_mul,(functional A h).integral_comp_comm hi,integral_const,probReal_univ,
    one_smul]

theorem law_lintegral {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsProbabilityMeasure Q]
    {g : X → ℝ} (hg : Measurable g) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂(law Q hg : Measure ℝ) = ∫⁻ x, φ (g x) ∂Q :=
  lintegral_map hφ hg

theorem laplace_eq_lintegral_expo {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q]
    {g : X → ℝ} (hg : Measurable g) (t : ℝ) : laplace (law Q hg) t = ∫⁻ x, expo t (g x) ∂Q :=
  law_lintegral hg (expo_measurable t)

variable {A θ} {μ : Measure E}

omit [CompleteSpace E] in
/-- For almost every noise the posterior has a first moment. -/
theorem posterior_integrable [IsProbabilityMeasure μ] (hi : Integrable (fun x : E => x) μ) (ε : ℝ) :
    ∀ᵐ z ∂noise, ∀ F : Measure E, Integrable (fun x : E => x) (weightedUpdate μ (noiseWeight A θ ε z) F) := by
  have hw := noise_weight_measurable A θ ε
  have hm : Measurable (Function.uncurry fun z x => noiseWeight A θ ε z x*‖x‖ₑ) :=
    hw.mul measurable_snd.eNorm
  have h₁ : ∫⁻ z, ∫⁻ x, noiseWeight A θ ε z x*‖x‖ₑ ∂μ ∂noise ≠ ∞ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h₂ (x : E) : ∫⁻ z, noiseWeight A θ ε z x*‖x‖ₑ ∂noise = ‖x‖ₑ := by
      rw [lintegral_mul_const' _ _ eNorm_ne_top,lintegral_noise_eq_one,one_mul]
    simp_rw [h₂]
    exact hi.2.ne
  filter_upwards
      [ae_lintegral_noiseWeight_mem_Ioo_zero (A := A) (θ := θ) (μ := μ) ε,
        ae_lt_top hm.lintegral_prod_right h₁]
    with z hz h₃ F
  refine ⟨measurable_id.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,weightedUpdate,ite_eq_left hz,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_noiseWeight A θ ε z) measurable_eNorm]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hz.1) h₃

variable [IsGaussian μ] {ι : Type*} {l : Filter ι} {e : ι → ℝ} {h : E} {f : E → ℝ}

theorem tendsto_posterior_transform (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) (t : ℝ) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => ∫⁻ x, expo t (scaledError A θ (e q.1) h q.2 x)
      ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q)) (outerLimit l fun _ => noise)
      (𝓝 (ENNReal.ofReal (exp (((‖A h‖^2).toNNReal:ℝ)*t^2/2)))) := by
  have hp : ∀ᶠ i in l, 0 < e i := (tendsto_nhdsWithin_iff.mp he).2
  exact tendsto_matched_transform (P := fun _ => noise) (ρ := fun _ => μ)
      (w := fun i => noiseWeight A θ (e i))
    (g := fun i z x => noiseWeight A θ (e i) z (x+(t*e i) • h))
    (f := fun i => scaledError A θ (e i) h) (fun i z => measurable_noiseWeight A θ (e i) z)
    (fun i z => measurable_scaledError A θ (e i) h z)
      (.of_forall fun i => ae_lintegral_noiseWeight_mem_Ioo_zero (e i))
    (hp.mono fun i hi => matched_ae hi.ne' h t) (tendsto_shifted_evidence hc hs he hb t) F

/-- The posterior mean and the efficient estimator differ by less than the noise level, (2.9). -/
theorem tendsto_scaledError (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) [∀ q, IsProbabilityMeasure (F q)] :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => scaledError A θ (e q.1) h q.2
      (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))) (outerLimit l fun _ => noise) (𝓝 0) := by
  have h₁ := eventually_integrable_and_tendsto_integral (P := fun q : Σ _ : ι, ℕ → ℝ => law
    (weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))
      (measurable_scaledError A θ (e q.1) h q.2))
    (l := outerLimit l fun _ => noise) (v := (‖A h‖^2).toNNReal) fun t => by
      simp_rw [laplace_eq_lintegral_expo]
      exact tendsto_posterior_transform hc hs he hb F t
  have hi : Integrable (fun x : E => x) μ := IsGaussian.integrable_id
  refine h₁.2.congr' (eventually_outerLimit (p := fun q : Σ _ : ι, ℕ → ℝ => _ = scaledError A θ (e q.1) h
    q.2 (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))) (.of_forall fun i => ?_))
  filter_upwards [posterior_integrable (A := A) (θ := θ) hi (e i)] with z hz
  rw [scaledError_eq_integral_scaledError A θ (e i) h (hz (F ⟨i,z⟩))]
  exact integral_map (measurable_scaledError A θ (e i) h z).aemeasurable
    measurable_id.aestronglyMeasurable

/-- Corollary 3: the posterior law centered at the posterior mean is asymptotically normal. -/
theorem tendsto_centered_normal (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) [∀ q, IsProbabilityMeasure (F q)] :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => law (weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))
      (show Measurable fun x => (functional A h x-functional A h
        (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q)))/e q.1 by fun_prop))
      (outerLimit l fun _ => noise) (𝓝 (centered (‖A h‖^2).toNNReal)) := by
  refine tendsto_weak_gaussian fun t => ?_
  have h₁ := tendsto_lintegral_expo (P := fun q : Σ _ : ι, ℕ → ℝ => law
    (weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))
      (measurable_scaledError A θ (e q.1) h q.2))
    (l := outerLimit l fun _ => noise) (v := (‖A h‖^2).toNNReal) (fun t => by
      simp_rw [laplace_eq_lintegral_expo]
      exact tendsto_posterior_transform hc hs he hb F t) (tendsto_scaledError hc hs he hb F) t
  refine h₁.congr fun q => ?_
  have h₂ (c : ℝ) : Measurable fun y : ℝ => expo t (y-c) :=
    (expo_measurable t).comp (measurable_id.sub_const c)
  rw [laplace_eq_lintegral_expo,law_lintegral (measurable_scaledError A θ (e q.1) h q.2) (h₂ _)]
  exact lintegral_congr fun x => by rw [scaled_error_sub]

end NonparametricBayes.InverseProblem

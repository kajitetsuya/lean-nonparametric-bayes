/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.InverseModel

/-! # Bernstein–von Mises theorems for linear inverse problems
Giordano and Kekkonen, arXiv:1811.04058v4, Theorem 2 and Corollaries 3 and 5, PDF pp. 5–6. All limits are in probability under the law of the data at a fixed truth, for every version of the posterior. The direction `h` satisfies a dual bound relative to the prior, which means that it lies in the reproducing kernel Hilbert space. The estimator is a function of the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open WhiteNoise FractionalPosterior CredibleInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The efficient estimator is minus the linear series of the data. -/
theorem ae_neg_linearSeries_eq_estimator (A : E →L[ℝ] Coord) (θ : E) (ε : ℝ) (h : E) :
    ∀ᵐ z ∂noise, -linearSeries (A h) (observe A ε θ z) = estimator A θ ε h z := by
  filter_upwards [(noise_series (hasSum_sq (A h)).summable).1] with z hz
  have h₁ : sumsTo (fun i => A h i*A θ i) (inner ℝ (A θ) (A h)) := by
    have := (lp.hasSum_inner (𝕜 := ℝ) (A θ) (A h)).tendsto_sum_nat
    unfold sumsTo prefixSum
    convert this using 3 with n i
  have h₂ : linearSeries (A h) (observe A ε θ z) = inner ℝ (A θ) (A h)+ε*linearSeries (A h) z := by
    refine sumsTo.ordered_eq ?_
    convert h₁.add (hz.scale ε) using 2 with i
    simp only [observe]
    ring
  rw [h₂,estimator,functional_apply]
  ring

/-- Admissible directions satisfy the dual bound with some constant. -/
def Admissible [MeasurableSpace E] (μ : Measure E) (h : E) : Prop :=
  ∃ C : ℝ, ∀ M : StrongDual ℝ E, |M h| ≤ C*√(∫ x, M x^2 ∂μ)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {A : E →L[ℝ] Coord} {θ h : E} {μ : Measure E} [IsGaussian μ] {ι : Type*} {l : Filter ι} {e : ι → ℝ}

theorem Admissible.exists_score (ha : Admissible μ h) : ∃ f, ShiftScore μ h f := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨f,hf,_⟩ := NonparametricBayes.exists_score (μ := μ) (abs_nonneg C) h fun M =>
    (hC M).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _))
  exact ⟨f,hf⟩

variable {R : ι → Kernel (ℕ → ℝ) E} [∀ i, IsMarkovKernel (R i)]

omit [CompleteSpace E] in
theorem posterior_updates (he : Tendsto e l (𝓝[>] 0)) (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) :
    ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise, 0 < e q.1 ∧ R q.1 (observe A (e q.1) θ q.2) =
      weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (R q.1 (observe A (e q.1) θ q.2)) :=
  eventually_outerLimit (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi =>
    (ae_observe_eq_weightedUpdate (A := A) (θ := θ) (ne_of_gt hi) (hR i)).mono fun _ hz =>
      ⟨hi,hz _⟩)

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem tendsto_to_data (he : Tendsto e l (𝓝[>] 0)) {β : Type*} {g : (Σ _ : ι, ℕ → ℝ) → β}
    {L : Filter β}
    (h : Tendsto (fun q : Σ _ : ι, ℕ → ℝ => g ⟨q.1,observe A (e q.1) θ q.2⟩)
      (outerLimit l fun _ => noise) L) : Tendsto g (outerLimit l fun i => response A (e i) θ) L :=
  tendsto_outer_transfer (P := fun _ => noise) (T := fun i => observe A (e i) θ)
    (((tendsto_nhdsWithin_iff.mp he).2).mono fun _ hi =>
      (observeEquiv A θ (ne_of_gt hi)).measurableEmbedding) h

theorem law_congr {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (h : P = Q)
    (h' : f = g) : law P hf = law Q hg := by
  subst h h'
  rfl

/-- Theorem 2: the posterior law of the functional around the efficient estimator. -/
theorem tendsto_inverse_normal (hc : (∫ x, x ∂μ) = 0) (ha : Admissible μ h)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => law (R q.1 q.2)
      (show Measurable fun x => (functional A h x-(-linearSeries (A h) q.2))/e q.1 by fun_prop))
      (outerLimit l fun i => response A (e i) θ) (𝓝 (centered (‖A h‖^2).toNNReal)) := by
  obtain ⟨f,hs⟩ := ha.exists_score
  refine tendsto_to_data he ?_
  have h₁ : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise,
      -linearSeries (A h) (observe A (e q.1) θ q.2) = estimator A θ (e q.1) h q.2 :=
    eventually_outerLimit (.of_forall fun i => ae_neg_linearSeries_eq_estimator A θ (e i) h)
  refine (tendsto_posterior_normal hc hs he hb fun q => R q.1 (observe A (e q.1) θ q.2)).congr' ?_
  filter_upwards [posterior_updates (θ := θ) he hR,h₁] with q hq hz
  refine (law_congr _ _ hq.2 (funext fun x => ?_)).symm
  rw [hz,scaled_error_eq A θ (e q.1) h hq.1.ne']

/-- The posterior mean of the functional is asymptotically equal to the efficient estimator, (2.9). -/
theorem tendsto_functional_integral_snd (hc : (∫ x, x ∂μ) = 0) (ha : Admissible μ h)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => (functional A h (∫ x, x ∂R q.1 q.2)-(-linearSeries (A h) q.2))/e q.1)
      (outerLimit l fun i => response A (e i) θ) (𝓝 0) := by
  obtain ⟨f,hs⟩ := ha.exists_score
  refine tendsto_to_data he ?_
  have h₁ : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise,
      -linearSeries (A h) (observe A (e q.1) θ q.2) = estimator A θ (e q.1) h q.2 :=
    eventually_outerLimit (.of_forall fun i => ae_neg_linearSeries_eq_estimator A θ (e i) h)
  refine (tendsto_scaledError hc hs he hb fun q => R q.1 (observe A (e q.1) θ q.2)).congr' ?_
  filter_upwards [posterior_updates (θ := θ) he hR,h₁] with q hq hz
  rw [← hq.2,scaled_error_eq A θ (e q.1) h hq.1.ne',← hz]

/-- Corollary 3: the posterior law of the functional around its posterior mean. -/
theorem tendsto_inverse_centered (hc : (∫ x, x ∂μ) = 0) (ha : Admissible μ h)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => law (R q.1 q.2)
      (show Measurable fun x => (functional A h x-functional A h (∫ x, x ∂R q.1 q.2))/e q.1 by fun_prop))
      (outerLimit l fun i => response A (e i) θ) (𝓝 (centered (‖A h‖^2).toNNReal)) := by
  obtain ⟨f,hs⟩ := ha.exists_score
  refine tendsto_to_data he ?_
  refine (tendsto_centered_normal hc hs he hb fun q => R q.1 (observe A (e q.1) θ q.2)).congr' ?_
  filter_upwards [posterior_updates (θ := θ) he hR] with q hq
  refine (law_congr _ _ hq.2 (funext fun x => ?_)).symm
  rw [← hq.2]

omit [CompleteSpace E] [IsGaussian μ] in
theorem posterior_mean_measurable (Q : Kernel (ℕ → ℝ) E) [IsMarkovKernel Q] (θ h : E) (ε : ℝ) :
    Measurable fun y => (functional A h (∫ x, x ∂Q y)-functional A h θ)/ε := by
  have h₁ : StronglyMeasurable fun y => ∫ x, x ∂Q y := StronglyMeasurable.integral_kernel stronglyMeasurable_id
  exact (((functional A h).continuous.measurable.comp h₁.measurable).sub_const _).div_const _

/-- The sampling law of the posterior mean of the functional, (2.10). -/
theorem tendsto_inverse_sampling [l.IsCountablyGenerated] (hc : (∫ x, x ∂μ) = 0)
    (ha : Admissible μ h)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) :
    Tendsto (fun i => law (response A (e i) θ) (posterior_mean_measurable (A := A) (R i) θ h (e i))) l
      (𝓝 (centered (‖A h‖^2).toNNReal)) := by
  obtain ⟨f,hs⟩ := ha.exists_score
  have hm (i : ι) : Measurable (observe A (e i) θ) := (observe_measurable A (e i)).of_uncurry_left
  let G : ι → Kernel (ℕ → ℝ) E := fun i => (R i).comap (observe A (e i) θ) (hm i)
  refine (tendsto_sampling_normal hc hs he hb G).congr'
      (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ?_)
  refine Subtype.ext ?_
  change noise.map (meanError A θ μ (G i) (e i) h) = (noise.map (observe A (e i) θ)).map _
  rw [Measure.map_map (posterior_mean_measurable (A := A) (R i) θ h (e i)) (hm i)]
  refine Measure.map_congr
      ((ae_observe_eq_weightedUpdate (A := A) (θ := θ) (ne_of_gt hi) (hR i)).mono fun z hz => ?_)
  rw [meanError,← hz (G i z)]
  rfl

variable {r : (Σ _ : ι, ℕ → ℝ) → ℝ} {p z₀ : ℝ}

omit [CompleteSpace E] in
theorem eventually_measure_weightedUpdate_eq (he : Tendsto e l (𝓝[>] 0))
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i))
    (hr : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response A (e i) θ,
      R q.1 q.2 {x | |functional A h x-functional A h (∫ x, x ∂R q.1 q.2)| ≤ r q} = ENNReal.ofReal p) :
    ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise,
      weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (R q.1 (observe A (e q.1) θ q.2))
        {x | |functional A h x-functional A h (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2)
          (R q.1 (observe A (e q.1) θ q.2)))| ≤ r ⟨q.1,observe A (e q.1) θ q.2⟩} = ENNReal.ofReal p := by
  have h₁ : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise,
      R q.1 (observe A (e q.1) θ q.2) {x | |functional A h x-functional A h
        (∫ x, x ∂R q.1 (observe A (e q.1) θ q.2))| ≤ r ⟨q.1,observe A (e q.1) θ q.2⟩} =
          ENNReal.ofReal p := by
    change Tendsto (fun i => response A (e i) θ {y | ¬R i y {x | |functional A h x-functional A h
      (∫ x, x ∂R i y)| ≤ r ⟨i,y⟩} = ENNReal.ofReal p}) l (𝓝 0) at hr
    refine hr.congr' (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ?_)
    exact (observeEquiv A θ (ne_of_gt hi)).measurableEmbedding.map_apply noise _
  filter_upwards [posterior_updates (θ := θ) he hR,h₁] with q hq h₂
  rwa [← hq.2]

/-- Corollary 5: the exact credible radius. -/
theorem tendsto_inverse_radius (hc : (∫ x, x ∂μ) = 0) (ha : Admissible μ h)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) (hv : A h ≠ 0)
    (hz : 0 < z₀) (hp : nominal z₀ = ENNReal.ofReal p)
    (hr : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response A (e i) θ,
      R q.1 q.2 {x | |functional A h x-functional A h (∫ x, x ∂R q.1 q.2)| ≤ r q} = ENNReal.ofReal p) :
    Tendsto (fun q => r q/e q.1) (outerLimit l fun i => response A (e i) θ) (𝓝 (z₀*‖A h‖)) := by
  obtain ⟨f,hs⟩ := ha.exists_score
  exact tendsto_to_data he
      (tendsto_credible_radius hc hs he hb _ hv hz hp
        (eventually_measure_weightedUpdate_eq he hR hr))

/-- Corollary 5: the coverage of the exact credible interval. -/
theorem inverse_coverage (hc : (∫ x, x ∂μ) = 0) (ha : Admissible μ h)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (hR : ∀ i, IsPosterior μ (response A (e i)) (R i)) (hv : A h ≠ 0)
    (hz : 0 < z₀) (hp : nominal z₀ = ENNReal.ofReal p)
    (hr : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response A (e i) θ,
      R q.1 q.2 {x | |functional A h x-functional A h (∫ x, x ∂R q.1 q.2)| ≤ r q} = ENNReal.ofReal p) :
    Tendsto (fun i => response A (e i) θ {y | |functional A h θ-functional A h (∫ x, x ∂R i y)| ≤ r ⟨i,y⟩})
      l (𝓝 (ENNReal.ofReal p)) := by
  obtain ⟨f,hs⟩ := ha.exists_score
  refine (credible_coverage hc hs he hb _ hv hz hp
      (eventually_measure_weightedUpdate_eq he hR hr)).congr'
    (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ?_)
  refine Eq.trans ?_ ((observeEquiv A θ (ne_of_gt hi)).measurableEmbedding.map_apply noise _).symm
  refine measure_congr
      ((ae_observe_eq_weightedUpdate (A := A) (θ := θ) (ne_of_gt hi) (hR i)).mono fun z hz' => ?_)
  change |_-functional A h (∫ x, x ∂weightedUpdate μ _ (R i (observe A (e i) θ z)))| ≤ _ ↔
    |_-functional A h (∫ x, x ∂R i (observe A (e i) θ z))| ≤ _
  rw [← hz' (R i (observe A (e i) θ z))]
  rfl

/-- The posterior mean is a genuine Bochner integral for almost every observation. -/
theorem ae_integrable_id_posterior {A : E →L[ℝ] Coord} {ε : ℝ} (hε : ε ≠ 0) {Q : Kernel (ℕ → ℝ) E}
    [IsMarkovKernel Q]
    (hQ : IsPosterior μ (response A ε) Q) : ∀ᵐ y ∂response A ε θ, Integrable (fun x : E => x) (Q y) := by
  refine (observeEquiv A θ hε).measurableEmbedding.ae_map_iff.mpr ?_
  have hi : Integrable (fun x : E => x) μ := IsGaussian.integrable_id
  filter_upwards
      [ae_observe_eq_weightedUpdate (A := A) (θ := θ) hε hQ,
        posterior_integrable (A := A) (θ := θ) hi ε] with z h₁ h₂
  change Integrable _ (Q (observe A ε θ z))
  rw [h₁ (Q (observe A ε θ z))]
  exact h₂ _

/-- Exact radii exist for almost every observation when the functional is nonzero. -/
theorem inverse_radius_exists (hc : (∫ x, x ∂μ) = 0) (ha : Admissible μ h) (hv : A h ≠ 0)
    (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : ε ≠ 0) {Q : Kernel (ℕ → ℝ) E} [IsMarkovKernel Q]
    (hQ : IsPosterior μ (response A ε) Q) : ∀ᵐ y ∂response A ε θ, ∀ c : ℝ,
      ∃ s : ℝ, 0 < s ∧ Q y {x | |functional A h x-c| ≤ s} = ENNReal.ofReal p := by
  obtain ⟨f,hs⟩ := ha.exists_score
  refine (observeEquiv A θ hε).measurableEmbedding.ae_map_iff.mpr ?_
  filter_upwards
      [ae_observe_eq_weightedUpdate (A := A) (θ := θ) hε hQ,
        ae_exists_measure_weightedUpdate_eq (A := A) (θ := θ) hc hs hv hp ε]
    with z h₁ h₂ c
  obtain ⟨s,h₃,h₄⟩ := h₂ (Q (observe A ε θ z)) c
  refine ⟨s,h₃,?_⟩
  change Q (observe A ε θ z) _ = _
  rw [h₁ (Q (observe A ε θ z))]
  exact h₄

end NonparametricBayes.InverseProblem

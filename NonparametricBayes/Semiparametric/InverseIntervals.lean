/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.InverseCenter
public import NonparametricBayes.Semiparametric.RadiusLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Sampling limits and credible intervals for linear inverse problems
Giordano and Kekkonen, arXiv:1811.04058v4, (2.10) and Corollary 5, PDF p. 6 and supplement p. 28. The interval is centered at the functional of the posterior mean, and its radius has exact posterior content. The radius may depend on the data in any way, since the coverage bounds use outer measure. A nonzero functional is necessary for exact content, and it makes exact radii exist.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open WhiteNoise FractionalPosterior CredibleInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {A : E →L[ℝ] Coord} {θ : E} {μ : Measure E}
    [IsGaussian μ] {ι : Type*} {l : Filter ι} {e : ι → ℝ} {h : E} {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem scaledError_eq_linearSeries (ε : ℝ) (z : ℕ → ℝ) : scaledError A θ ε h z θ =
    linearSeries (A h) z := by
  rw [scaledError,shiftAt,sub_self,map_zero,smul_zero,inner_zero_left,sub_zero]

/-- The posterior mean of the functional has the error of the efficient estimator. -/
theorem tendsto_functional_integral_weightedUpdate (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) [∀ q, IsProbabilityMeasure (F q)] :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => (functional A h (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2)
      (F q))-functional A h θ)/e q.1+linearSeries (A h) q.2) (outerLimit l fun _ => noise) (𝓝 0) := by
  refine (tendsto_scaledError hc hs he hb F).congr fun q => ?_
  rw [← scaled_error_sub A θ (e q.1) h q.2,scaledError_eq_linearSeries,sub_add_cancel]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem map_neg_linearSeries_eq_gaussianReal_zero (h : E) :
    noise.map (fun z => -linearSeries (A h) z) =
    gaussianReal 0 (‖A h‖^2).toNNReal := by
  have h₁ := gaussianReal_map_neg (μ := 0) (v := (‖A h‖^2).toNNReal)
  rw [neg_zero,← (linear_square (A h)).1,Measure.map_map measurable_neg (measurable_linearSeries _)] at h₁
  rw [← (linear_square (A h)).1]
  exact h₁

/-- The scaled sampling error of the posterior mean. -/
def meanError (A : E →L[ℝ] Coord) (θ : E) (μ : Measure E) (G : Kernel (ℕ → ℝ) E) (ε : ℝ) (h : E)
    (z : ℕ → ℝ) : ℝ :=
  (functional A h (∫ x, x ∂weightedUpdate μ (noiseWeight A θ ε z) (G z))-functional A h θ)/ε

omit [CompleteSpace E] in
theorem mean_error_measurable (G : Kernel (ℕ → ℝ) E) [IsMarkovKernel G] (ε : ℝ) :
    Measurable (meanError A θ μ G ε h) := by
  have h₁ : StronglyMeasurable fun z => ∫ x, x ∂updateKernel μ (noiseWeight A θ ε)
      (noise_weight_measurable A θ ε) G z :=
    StronglyMeasurable.integral_kernel stronglyMeasurable_id
  exact (((functional A h).continuous.measurable.comp h₁.measurable).sub_const _).div_const _

/-- The sampling distribution of the posterior mean of the functional is asymptotically normal, (2.10). -/
theorem tendsto_sampling_normal [l.IsCountablyGenerated] (hc : (∫ x, x ∂μ) = 0)
    (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (G : ι → Kernel (ℕ → ℝ) E) [∀ i, IsMarkovKernel (G i)] :
    Tendsto (fun i => law noise (mean_error_measurable (A := A) (θ := θ) (μ := μ) (h := h) (G i) (e i))) l
      (𝓝 (centered (‖A h‖^2).toNNReal)) := by
  have hm : Measurable fun z => -linearSeries (A h) z := (measurable_linearSeries _).neg
  have h₁ := tendsto_functional_integral_weightedUpdate hc hs he hb fun q => G q.1 q.2
  have h₂ : TendstoInMeasure noise ((fun i => meanError A θ μ (G i) (e i) h)-
      fun _ z => -linearSeries (A h) z) l 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro r hr
    refine (tendsto_outerLimit_iff.mp h₁ (Ioo (-r) r) (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)).congr
      fun i => ?_
    congr 1
    ext z
    simp only [mem_ofPred_eq,Pi.sub_apply,Pi.zero_apply,sub_zero,sub_neg_eq_add,norm_eq_abs,← not_lt,
      abs_lt,mem_Ioo]
    rfl
  have h₃ := tendstoInDistribution_of_tendstoInMeasure_sub (l := l) (μ' := noise)
    (fun i => meanError A θ μ (G i) (e i) h) (fun z => -linearSeries (A h) z)
    (tendstoInDistribution_const hm.aemeasurable) h₂
    fun i => (mean_error_measurable (G i) (e i)).aemeasurable
  refine (congrArg (fun Q : ProbabilityMeasure ℝ => Tendsto _ l (𝓝 Q)) (Subtype.ext ?_)).mp h₃.tendsto
  exact map_neg_linearSeries_eq_gaussianReal_zero h

variable {R : (Σ _ : ι, ℕ → ℝ) → ℝ} {p z₀ : ℝ}

/-- Corollary 5: an exact credible radius has the size of the normal quantile. -/
theorem tendsto_credible_radius (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) [∀ q, IsProbabilityMeasure (F q)] (hv : A h ≠ 0)
    (hz : 0 < z₀) (hp : nominal z₀ = ENNReal.ofReal p)
    (hR : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise,
      weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q) {x | |functional A h x-functional A h
        (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))| ≤ R q} = ENNReal.ofReal p) :
    Tendsto (fun q => R q/e q.1) (outerLimit l fun _ => noise) (𝓝 (z₀*‖A h‖)) := by
  have hv' : 0 < (‖A h‖^2).toNNReal := toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hv) 2)
  have h₁ :=
      tendsto_radius (r := fun q => R q/e q.1) hv' (tendsto_centered_normal hc hs he hb F) hz hp ?_
  · rwa [coe_toNNReal _ (sq_nonneg _),sqrt_sq (norm_nonneg _)] at h₁
  have hp' : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise, 0 < e q.1 :=
    eventually_outerLimit (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ae_of_all _ fun _ => hi)
  filter_upwards [hR,hp'] with q hq hi
  rw [← hq]
  refine (Measure.map_apply (by fun_prop) measurableSet_Icc).trans (congrArg _ ?_)
  ext x
  change _ ∈ Icc _ _ ↔ |_| ≤ _
  rw [mem_Icc,← abs_le,abs_div,abs_of_pos hi,div_le_div_iff_of_pos_right hi]

/-- Corollary 5: the credible interval with exact content has asymptotically exact coverage. -/
theorem credible_coverage (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) [∀ q, IsProbabilityMeasure (F q)] (hv : A h ≠ 0)
    (hz : 0 < z₀) (hp : nominal z₀ = ENNReal.ofReal p)
    (hR : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun _ => noise,
      weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q) {x | |functional A h x-functional A h
        (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))| ≤ R q} = ENNReal.ofReal p) :
    Tendsto (fun i => noise {z | |functional A h θ-functional A h
      (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e i) z) (F ⟨i,z⟩))| ≤ R ⟨i,z⟩}) l (𝓝 (ENNReal.ofReal p)) := by
  have hv' : 0 < (‖A h‖^2).toNNReal := toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hv) 2)
  have hs' : √(((‖A h‖^2).toNNReal:ℝ≥0):ℝ) = ‖A h‖ := by
    rw [coe_toNNReal _ (sq_nonneg _),sqrt_sq (norm_nonneg _)]
  let X := fun z : ℕ → ℝ => z₀*‖A h‖-|linearSeries (A h) z|
  have hX : Measurable X := by
    have := measurable_linearSeries (A h)
    fun_prop
  have hL (S : Set ℝ) (hS : MeasurableSet S) : noise (linearSeries (A h) ⁻¹' S) =
      gaussianReal 0 (‖A h‖^2).toNNReal S := by
    rw [← (linear_square (A h)).1,Measure.map_apply (measurable_linearSeries _) hS]
  have h₀ : noise {z | X z = 0} = 0 := by
    refine measure_mono_null (t := linearSeries (A h) ⁻¹' {z₀*‖A h‖,-(z₀*‖A h‖)}) (fun z hz => ?_) ?_
    · have h₁ : |linearSeries (A h) z| = z₀*‖A h‖ := by
        linarith [show z₀*‖A h‖-|linearSeries (A h) z| = 0 from hz]
      exact eq_or_eq_neg_of_abs_eq h₁
    · rw [hL _ (Set.toFinite _).measurableSet]
      exact gaussianReal_absolutelyContinuous 0 hv'.ne' ((Set.toFinite _).measure_zero volume)
  have h₁ : noise {z | 0 ≤ X z} = ENNReal.ofReal p := by
    rw [← hp,← measure_gaussianReal_eq_nominal hv',hs',← hL _ measurableSet_Icc]
    congr 1
    ext z
    change 0 ≤ z₀*‖A h‖-|linearSeries (A h) z| ↔ linearSeries (A h) z ∈ Icc _ _
    rw [sub_nonneg,abs_le,mem_Icc]
  let T := fun q : Σ _ : ι, ℕ → ℝ => (functional A h (∫ x, x ∂weightedUpdate μ (noiseWeight A θ (e q.1) q.2)
    (F q))-functional A h θ)/e q.1
  have h₂ : Tendsto (fun q => |T q|-|linearSeries (A h) q.2|) (outerLimit l fun _ => noise) (𝓝 0) := by
    refine squeeze_zero_norm (fun q => ?_)
        (by simpa using (tendsto_functional_integral_weightedUpdate hc hs he hb F).abs)
    rw [norm_eq_abs,← abs_neg (linearSeries (A h) q.2)]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [sub_neg_eq_add]
  have h₃ : Tendsto (fun q => (R q/e q.1-z₀*‖A h‖)-(|T q|-|linearSeries (A h) q.2|))
      (outerLimit l fun _ => noise) (𝓝 0) := by
    simpa using ((tendsto_credible_radius hc hs he hb F hv hz hp hR).sub_const (z₀*‖A h‖)).sub h₂
  have h₄ := tendsto_event hX h₀ h₃
  rw [h₁] at h₄
  refine h₄.congr' (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ?_)
  have hi' : 0 < e i := hi
  congr 1
  ext z
  change 0 ≤ z₀*‖A h‖-|linearSeries (A h) z|+((R ⟨i,z⟩/e i-z₀*‖A h‖)-
    (|(_-functional A h θ)/e i|-|linearSeries (A h) z|)) ↔ |functional A h θ-_| ≤ R ⟨i,z⟩
  rw [abs_sub_comm (functional A h θ),abs_div,abs_of_pos hi']
  refine Iff.trans ?_ (div_le_div_iff_of_pos_right hi')
  dsimp only
  constructor <;> intro h <;> linarith

/-- The prior law of a nonzero functional has no atoms. -/
theorem functional_atomless_eq_zero (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f) (hv : A h ≠ 0)
    (a : ℝ) :
    μ {x | functional A h x = a} = 0 := by
  let M := functional A h
  have h₀ : 0 ≤ ∫ x, M x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₁ : ∫ x, M x^2 ∂μ ≠ 0 := by
    intro hn
    have hi : Integrable (fun x => M x^2) μ := (IsGaussian.memLp_dual μ M 2 (by simp)).integrable_sq
    have h₂ := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hn
    have h₃ : M h = 0 := by
      rw [hs.pairing M,← integral_zero E ℝ (μ := μ)]
      refine integral_congr_ae (h₂.mono fun x hx => ?_)
      have : M x = 0 := pow_eq_zero_iff two_ne_zero |>.mp hx
      simp [this]
    rw [show M h = _ from functional_apply A h h,real_inner_self_eq_norm_sq,neg_eq_zero] at h₃
    exact hv (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₃))
  have h₂ := dual_law_eq hc M
  have h₃ : μ.map M {a} = 0 := by
    rw [h₂]
    exact gaussianReal_absolutelyContinuous 0 (toNNReal_pos.mpr (h₀.lt_of_ne' h₁)).ne' volume_singleton
  rwa [Measure.map_apply M.measurable (measurableSet_singleton a)] at h₃

/-- Exact credible radii exist for almost every observation when the functional is nonzero. -/
theorem ae_exists_measure_weightedUpdate_eq (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (hv : A h ≠ 0)
    (hp : p ∈ Ioo (0:ℝ) 1) (ε : ℝ) : ∀ᵐ z ∂noise, ∀ (F : Measure E) [IsProbabilityMeasure F] (c : ℝ),
      ∃ r : ℝ, 0 < r ∧ weightedUpdate μ (noiseWeight A θ ε z) F {x | |functional A h x-c| ≤ r} =
        ENNReal.ofReal p := by
  filter_upwards [ae_lintegral_noiseWeight_mem_Ioo_zero (A := A) (θ := θ) (μ := μ) ε] with z hz F _
      c
  have hm : Measurable (functional A h) := (functional A h).measurable
  have := isProbabilityMeasure_map (weightedUpdate μ (noiseWeight A θ ε z) F) hm.aemeasurable
  obtain ⟨r,hr,h₁⟩ :=
      exists_exact_radius (Q := (weightedUpdate μ (noiseWeight A θ ε z) F).map (functional A h))
    (fun x => by
      rw [Measure.map_apply hm (measurableSet_singleton x)]
      exact absolutelyContinuous_weightedUpdate hz (functional_atomless_eq_zero hc hs hv x)) c hp
  refine ⟨r,hr,?_⟩
  rw [← h₁,Measure.map_apply hm measurableSet_Icc]
  congr 1
  ext x
  change |_| ≤ r ↔ _ ∈ Icc _ _
  rw [abs_le,mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

end NonparametricBayes.InverseProblem

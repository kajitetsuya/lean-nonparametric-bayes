/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.InverseTheorem
public import NonparametricBayes.GaussianProcess.CovarianceSupport
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # The printed conditions for linear inverse problems
Giordano and Kekkonen, arXiv:1811.04058v4, Section 2 and Condition 1, PDF pp. 4–5. The parameter space `W₁` is dense in the space `E` of the prior, and the forward map extends to `E`. Every separable Hilbert space of observations embeds in the coordinate space. When the embedding is not onto, the data have extra coordinates of pure noise. The likelihood ratios do not use them. Condition 1 uses an extended concentration function, so an empty feasible set makes it infinite. The proofs use only the finiteness of that function along vanishing radii, so neither its size nor the lower bound on the rate matters here. The estimator is called efficient as in the source, and no optimality is proved.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem

/-- Every separable real Hilbert space embeds isometrically in the coordinate space. -/
theorem nonempty_linearIsometry_id_real (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W] : Nonempty (W →ₗᵢ[ℝ] Coord) := by
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℝ W
  have hw : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2)) (fun i k hik => ?_)
      (fun _ => Metric.isOpen_ball) fun i => ⟨b i,Metric.mem_ball_self (by norm_num)⟩
    refine Metric.ball_disjoint_ball ?_
    have h₁ : ‖b i-b k‖^2 = 2 := by
      rw [norm_sub_sq_real,b.orthonormal.1,b.orthonormal.1,b.orthonormal.2 hik]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i-b k)]
  obtain ⟨g,hg⟩ := exists_injective_nat w
  let c : HilbertBasis ℕ ℝ Coord := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ Coord)
  exact ⟨((c.orthonormal.comp g hg).orthogonalFamily.linearIsometry).comp b.repr.toLinearIsometry⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W₁ W₂ : Type*} [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] [CompleteSpace W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    [CompleteSpace W₂]

/-- The forward map in coordinates. -/
def coordinateMap (J : W₂ →ₗᵢ[ℝ] Coord) (B : E →L[ℝ] W₂) : E →L[ℝ] Coord := J.toContinuousLinearMap.comp B

omit [CompleteSpace W₂] in
theorem coordinate_norm (J : W₂ →ₗᵢ[ℝ] Coord) (B : E →L[ℝ] W₂) (x : E) : ‖coordinateMap J B x‖ = ‖B x‖ :=
  J.norm_map _

/-- The source condition `ψ = -B* B h` identifies the functional with the inner product with `ψ`. -/
theorem functional_coordinateMap_eq_inner (J : W₂ →ₗᵢ[ℝ] Coord) (B : E →L[ℝ] W₂) (j : W₁ →L[ℝ] E)
    {h : E} {ψ : W₁}
    (hψ : ψ = -(B.comp j).adjoint (B h)) (x : W₁) : functional (coordinateMap J B) h (j x) = inner ℝ x ψ := by
  rw [functional_apply,hψ,inner_neg_right,ContinuousLinearMap.adjoint_inner_right]
  exact congrArg Neg.neg (J.inner_map_map _ _)

/-- The functional is the only continuous extension from the dense parameter space. -/
theorem eq_functional_of_inner (J : W₂ →ₗᵢ[ℝ] Coord) (B : E →L[ℝ] W₂) (j : W₁ →L[ℝ] E)
    (hj : DenseRange j) {h : E}
    {ψ : W₁} (hψ : ψ = -(B.comp j).adjoint (B h)) (M : StrongDual ℝ E) (hM : ∀ x, M (j x) = inner ℝ x ψ) :
    M = functional (coordinateMap J B) h := by
  refine DFunLike.coe_injective (hj.equalizer M.continuous (functional _ h).continuous (funext fun x => ?_))
  exact (hM x).trans (functional_coordinateMap_eq_inner J B j hψ x).symm

/-- A nonzero representer gives a positive limiting variance. -/
theorem coordinateMap_ne_zero (J : W₂ →ₗᵢ[ℝ] Coord) (B : E →L[ℝ] W₂) (j : W₁ →L[ℝ] E) {h : E}
    {ψ : W₁}
    (hψ : ψ = -(B.comp j).adjoint (B h)) (h₀ : ψ ≠ 0) : coordinateMap J B h ≠ 0 := by
  intro hn
  have h₁ : B h = 0 := norm_eq_zero.mp (by rw [← coordinate_norm J B,hn,norm_zero])
  exact h₀ (by rw [hψ,h₁,map_zero,neg_zero])

variable [MeasurableSpace E]

/-- The concentration function of the prior at `θ`, with closed balls as in the source. -/
def concentration (μ : Measure E) (θ : E) (r : ℝ) : ℝ≥0∞ :=
  (⨅ (C : ℝ≥0) (h : E) (_ : ‖h-θ‖ ≤ r) (_ : ∀ M : StrongDual ℝ E, |M h| ≤ C*√(∫ x, M x^2 ∂μ)),
    ((C^2/2 : ℝ≥0) : ℝ≥0∞))+(-ENNReal.log (μ (Metric.closedBall 0 r))).toENNReal

/-- Condition 1. The constant `c` can be any real number here, while the source takes a bound for the
forward map. -/
structure RateCondition {ι : Type*} (l : Filter ι) (μ : Measure E) (θ : E) (c : ℝ) (e δ : ι → ℝ) : Prop where
  vanishing : Tendsto δ l (𝓝 0)
  slower : Tendsto (fun i => δ i/e i) l atTop
  concentrated : ∀ᶠ i in l, concentration μ θ (δ i/(2*c)) ≤ ENNReal.ofReal ((δ i/e i)^2)

theorem exists_concentration_feasible {μ : Measure E} {θ : E} {r : ℝ} (h : concentration μ θ r ≠ ∞)
    :
    ∃ x : E, ‖x-θ‖ ≤ r ∧ Admissible μ x := by
  by_contra hn
  push Not at hn
  refine h (ENNReal.add_eq_top.mpr (Or.inl ?_))
  refine iInf_eq_top.mpr fun C => iInf_eq_top.mpr fun x => iInf_eq_top.mpr fun h₁ => iInf_eq_top.mpr fun h₂ => ?_
  exact (hn x h₁ ⟨C,h₂⟩).elim

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsGaussian μ]

/-- Admissible points are in the support of the prior. -/
theorem admissible_support (hc : (∫ x, x ∂μ) = 0) {h : E} (ha : Admissible μ h) : h ∈ μ.support := by
  obtain ⟨C,hC⟩ := ha
  rw [gaussian_support hc]
  have h₁ : h ∈ closure (shiftBody μ |C|) := by
    refine (shiftBody_closure_iff hc (abs_nonneg C)).mpr fun M => ?_
    have h₂ : dualSize μ M = √(∫ x, M x^2 ∂μ) := by
      have h₀ : ∫ x, M x ∂μ = 0 := by rw [IsGaussian.integral_dual M,hc,map_zero]
      rw [← sqrt_sq (dualSize_nonneg μ M),dualSize_sq,covarianceBilinDual_self_eq_variance
        (IsGaussian.memLp_id μ 2 (by simp)),variance_of_integral_eq_zero M.measurable.aemeasurable h₀]
    rw [h₂]
    exact (hC M).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _))
  refine closure_mono (fun x hx => ?_) h₁
  obtain ⟨M,_,hM⟩ := hx
  exact ⟨M,hM⟩

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ] in
/-- The small ball condition holds at every point of the support of the prior. -/
theorem support_small_ball {θ : E} (h : θ ∈ μ.support) (A : E →L[ℝ] Coord) {r : ℝ} (h₀ : 0 < r) :
    μ {x | ‖A (x-θ)‖ < r} ≠ 0 := by
  have hn : {x | ‖A (x-θ)‖ < r} ∈ 𝓝 θ := by
    refine (A.continuous.comp (continuous_id.sub continuous_const)).norm.continuousAt.eventually_lt
      continuousAt_const ?_
    simpa using h₀
  exact ((Measure.mem_support_iff_forall θ).mp h _ hn).ne'

variable {ι : Type*} {l : Filter ι} {θ h : E} {c : ℝ} {e δ : ι → ℝ}

/-- Condition 1 puts the truth in the support of the prior. -/
theorem RateCondition.support [l.NeBot] (hr : RateCondition l μ θ c e δ) (hc : (∫ x, x ∂μ) = 0) :
    θ ∈ μ.support := by
  refine Measure.isClosed_support.closure_subset (Metric.mem_closure_iff.mpr fun s hs => ?_)
  have h₂ : Tendsto (fun i => δ i/(2*c)) l (𝓝 0) := by simpa using hr.vanishing.div_const (2*c)
  obtain ⟨i,h₃,h₄⟩ := (hr.concentrated.and (h₂.eventually (gt_mem_nhds hs))).exists
  obtain ⟨x,h₅,h₆⟩ := exists_concentration_feasible (h₃.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨x,admissible_support hc h₆,by rw [dist_comm,dist_eq_norm];exact h₅.trans_lt h₄⟩

variable (J : W₂ →ₗᵢ[ℝ] Coord) (B : E →L[ℝ] W₂) {j : W₁ →L[ℝ] E} {ψ : W₁}
    {R : ι → Kernel (ℕ → ℝ) E} [∀ i, IsMarkovKernel (R i)]

open FractionalPosterior CredibleInterval WhiteNoise

omit [CompleteSpace W₂] in
/-- Theorem 2 and Corollary 3 under the printed conditions. The third conclusion is (2.9), and the
fourth one is (2.10). -/
theorem linear_functional_bernstein_von_mises [l.NeBot] [l.IsCountablyGenerated] (hc : (∫ x, x ∂μ) = 0)
    (he : Tendsto e l (𝓝[>] 0)) (hr : RateCondition l μ θ c e δ) (ha : Admissible μ h)
    (hR : ∀ i, IsPosterior μ (response (coordinateMap J B) (e i)) (R i)) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => law (R q.1 q.2) (show Measurable fun x =>
      (functional (coordinateMap J B) h x-(-linearSeries (coordinateMap J B h) q.2))/e q.1 by fun_prop))
      (outerLimit l fun i => response (coordinateMap J B) (e i) θ) (𝓝 (centered (‖B h‖^2).toNNReal)) ∧
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => law (R q.1 q.2) (show Measurable fun x =>
      (functional (coordinateMap J B) h x-functional (coordinateMap J B) h (∫ x, x ∂R q.1 q.2))/e q.1
        by fun_prop))
      (outerLimit l fun i => response (coordinateMap J B) (e i) θ) (𝓝 (centered (‖B h‖^2).toNNReal)) ∧
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => (functional (coordinateMap J B) h (∫ x, x ∂R q.1 q.2)-
      (-linearSeries (coordinateMap J B h) q.2))/e q.1)
      (outerLimit l fun i => response (coordinateMap J B) (e i) θ) (𝓝 0) ∧
    Tendsto (fun i => law (response (coordinateMap J B) (e i) θ)
      (posterior_mean_measurable (A := coordinateMap J B) (R i) θ h (e i))) l
      (𝓝 (centered (‖B h‖^2).toNNReal)) := by
  have hb := fun r (h₀ : (0:ℝ) < r) => support_small_ball (hr.support hc) (coordinateMap J B) h₀
  rw [← coordinate_norm J B h]
  exact ⟨tendsto_inverse_normal hc ha he hb hR,tendsto_inverse_centered hc ha he hb hR,
      tendsto_functional_integral_snd hc ha he hb hR,
    tendsto_inverse_sampling hc ha he hb hR⟩

/-- Corollary 5 under the printed conditions, for a nonzero representer. -/
theorem credibleInterval_coverage_of_radius [l.NeBot] (hc : (∫ x, x ∂μ) = 0)
    (he : Tendsto e l (𝓝[>] 0)) (hr : RateCondition l μ θ c e δ) (ha : Admissible μ h)
    (hψ : ψ = -(B.comp j).adjoint (B h)) (h₀ : ψ ≠ 0)
    (hR : ∀ i, IsPosterior μ (response (coordinateMap J B) (e i)) (R i)) {p z₀ : ℝ} (hz : 0 < z₀)
    (hp : nominal z₀ = ENNReal.ofReal p) {r : (Σ _ : ι, ℕ → ℝ) → ℝ}
    (hq : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response (coordinateMap J B) (e i) θ,
      R q.1 q.2 {x | |functional (coordinateMap J B) h x-functional (coordinateMap J B) h
        (∫ x, x ∂R q.1 q.2)| ≤ r q} = ENNReal.ofReal p) :
    Tendsto (fun q => r q/e q.1) (outerLimit l fun i => response (coordinateMap J B) (e i) θ)
      (𝓝 (z₀*‖B h‖)) ∧
    Tendsto (fun i => response (coordinateMap J B) (e i) θ {y | |functional (coordinateMap J B) h θ-
      functional (coordinateMap J B) h (∫ x, x ∂R i y)| ≤ r ⟨i,y⟩}) l (𝓝 (ENNReal.ofReal p)) := by
  have hb := fun r (h₀ : (0:ℝ) < r) => support_small_ball (hr.support hc) (coordinateMap J B) h₀
  have hv := coordinateMap_ne_zero J B j hψ h₀
  rw [← coordinate_norm J B h]
  exact ⟨tendsto_inverse_radius hc ha he hb hR hv hz hp hq,
      inverse_coverage hc ha he hb hR hv hz hp hq⟩

/-- Corollary 5 for every content between zero and one, with exact radii that exist. -/
theorem credibleInterval_coverage [l.NeBot]
    (hc : (∫ x, x ∂μ) = 0)
    (he : Tendsto e l (𝓝[>] 0)) (hr : RateCondition l μ θ c e δ) (ha : Admissible μ h)
    (hψ : ψ = -(B.comp j).adjoint (B h)) (h₀ : ψ ≠ 0)
    (hR : ∀ i, IsPosterior μ (response (coordinateMap J B) (e i)) (R i)) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ nominal z₀ = ENNReal.ofReal p ∧ ∃ r : (Σ _ : ι, ℕ → ℝ) → ℝ,
      (∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response (coordinateMap J B) (e i) θ,
        R q.1 q.2 {x | |functional (coordinateMap J B) h x-functional (coordinateMap J B) h
          (∫ x, x ∂R q.1 q.2)| ≤ r q} = ENNReal.ofReal p) ∧
      Tendsto (fun q => r q/e q.1) (outerLimit l fun i => response (coordinateMap J B) (e i) θ)
        (𝓝 (z₀*‖B h‖)) ∧
      Tendsto (fun i => response (coordinateMap J B) (e i) θ {y | |functional (coordinateMap J B) h θ-
        functional (coordinateMap J B) h (∫ x, x ∂R i y)| ≤ r ⟨i,y⟩}) l (𝓝 (ENNReal.ofReal p)) := by
  classical
  obtain ⟨z₀,hz,hn⟩ := exists_nominal_eq hp
  let r : (Σ _ : ι, ℕ → ℝ) → ℝ := fun q => if h' : ∃ s : ℝ, R q.1 q.2 {x | |functional (coordinateMap J B) h x-
    functional (coordinateMap J B) h (∫ x, x ∂R q.1 q.2)| ≤ s} = ENNReal.ofReal p then h'.choose else 0
  have hq : ∀ᶠ q : Σ _ : ι, ℕ → ℝ in outerLimit l fun i => response (coordinateMap J B) (e i) θ,
        R q.1 q.2 {x | |functional (coordinateMap J B) h x-functional (coordinateMap J B) h
          (∫ x, x ∂R q.1 q.2)| ≤ r q} = ENNReal.ofReal p := by
    refine eventually_outerLimit (((tendsto_nhdsWithin_iff.mp he).2).mono fun i hi => ?_)
    filter_upwards
      [inverse_radius_exists (θ := θ) hc ha (coordinateMap_ne_zero J B j hψ h₀) hp (ne_of_gt hi)
        (hR i)] with y hy
    obtain ⟨s,_,hs⟩ := hy (functional (coordinateMap J B) h (∫ x, x ∂R i y))
    have h' : ∃ s : ℝ, R i y {x | |functional (coordinateMap J B) h x-
      functional (coordinateMap J B) h (∫ x, x ∂R i y)| ≤ s} = ENNReal.ofReal p := ⟨s,hs⟩
    simp only [r,dite_eq_left h']
    exact h'.choose_spec
  exact ⟨z₀,hz,hn,r,hq,credibleInterval_coverage_of_radius J B hc he hr ha hψ h₀ hR hz hn hq⟩

end NonparametricBayes.InverseProblem

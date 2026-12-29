/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SteinBound
public import NonparametricBayes.Semiparametric.VectorFields
public import NonparametricBayes.Semiparametric.TestFunctions

/-! # Bernstein–von Mises theorems from Stein's method
Rosa (2026), arXiv:2609.37939v1, Lemma 1, Theorem 1, and Corollary 1, PDF p. 8–10. The parameter space is a manifold, and the prior measure may be improper. A continuously differentiable functional and a vector field satisfy two approximate equations on the support of a smooth cutoff. Then the posterior law of the scaled functional is close to a normal law. The bound is not asymptotic. It holds for the total variation distance, which is stronger than the bounded Lipschitz distance of the paper.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.SteinTheorem
open VectorFields TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]

/-- The posterior law for a prior measure and a log likelihood. The prior measure may be improper. -/
def posterior (P₀ : Measure M) (l : M → ℝ) : Measure M :=
  (∫⁻ x, ENNReal.ofReal (Real.exp (l x)) ∂P₀)⁻¹ • P₀.withDensity fun x => ENNReal.ofReal (Real.exp (l x))

/-- The evidence is positive and finite. -/
def Proper (P₀ : Measure M) (l : M → ℝ) : Prop := ∫⁻ x, ENNReal.ofReal (Real.exp (l x)) ∂P₀ ≠ 0 ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (l x)) ∂P₀ ≠ ⊤

omit [TopologicalSpace M] in
theorem Proper.isProbabilityMeasure {P₀ : Measure M} {l : M → ℝ} (h : Proper P₀ l) : IsProbabilityMeasure (posterior P₀ l) := by
  refine ⟨?_⟩
  rw [posterior,smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,smul_eq_mul,ENNReal.inv_mul_cancel h.1 h.2]

/-- The largest absolute value of a function on the support of the cutoff. -/
def supOn (χ g : M → ℝ) : ℝ := ⨆ x : tsupport χ, abs (g x)

/-- The posterior mean of one minus the cutoff. -/
def outside (P₀ : Measure M) (l χ : M → ℝ) : ℝ := 1-∫ x, χ x ∂posterior P₀ l

/-- The posterior mean of the absolute derivative of the cutoff along the field. -/
def boundary (P₀ : Measure M) (V : ∀ x : M, TangentSpace I x) (l χ : M → ℝ) : ℝ := ∫ x, abs (along V χ x) ∂posterior P₀ l

variable {P₀ : Measure M} {V : ∀ x : M, TangentSpace I x} {δ l Φ χ : M → ℝ} {N σ ψ : ℝ}

omit [ChartedSpace H M] [MeasurableSpace M] in
theorem le_supOn (hχ : HasCompactSupport χ) (h₀ : ∀ x, 0 ≤ χ x) {g : M → ℝ} (hg : Continuous g) (x : M) : χ x*abs (g x) ≤ χ x*supOn χ g := by
  by_cases hx : x ∈ tsupport χ
  · have : CompactSpace (tsupport χ) := isCompact_iff_compactSpace.mp hχ
    have hc : Continuous fun x : tsupport χ => abs (g x) := (hg.comp continuous_subtypeVal).abs
    exact mul_le_mul_of_nonneg_left (le_ciSup (isCompact_range hc).bddAbove (⟨x,hx⟩ : tsupport χ)) (h₀ x)
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

omit [ChartedSpace H M] [MeasurableSpace M] in
theorem supOn_nonneg (χ g : M → ℝ) : 0 ≤ supOn χ g := Real.iSup_nonneg fun _ => abs_nonneg _

theorem boundary_nonneg : 0 ≤ boundary P₀ V l χ := integral_nonneg fun _ => abs_nonneg _

variable [IsManifold I 1 M]

/-- The conditions on the prior measure, the vector field, the log likelihood, the functional, and the cutoff. -/
structure Setting (P₀ : Measure M) (V : ∀ x : M, TangentSpace I x) (δ l Φ χ : M → ℝ) : Prop where
  field : Continuous fun x => (⟨x,V x⟩ : TangentBundle I M)
  divergence : IsDivergence P₀ V δ
  likelihood : ContMDiff I 𝓘(ℝ,ℝ) 1 l
  proper : Proper P₀ l
  functional : ContMDiff I 𝓘(ℝ,ℝ) 1 Φ
  cutoff : ContMDiff I 𝓘(ℝ,ℝ) 1 χ
  compact : HasCompactSupport χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1

/-- The condition of the second part holds for the corrected functional. -/
theorem Setting.corrected (h : Setting P₀ V δ l Φ χ) (hδ : ContMDiff I 𝓘(ℝ,ℝ) 1 δ) (N : ℝ) : Setting P₀ V δ l (fun x => Φ x-N⁻¹*δ x) χ :=
  ⟨h.field,h.divergence,h.likelihood,h.proper,(contDiff_fst.sub (contDiff_const.mul contDiff_snd) : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1-N⁻¹*p.2).comp_contMDiff (h.functional.prodMk_space hδ),h.cutoff,h.compact,h.nonneg,h.le_one⟩

variable [OpensMeasurableSpace M]

/-- **Integration by parts under the posterior law** for a function of the scaled functional. The function may be unbounded, since the cutoff has compact support. -/
theorem Setting.parts_eq_zero (h : Setting P₀ V δ l Φ χ) (hN : 0 < N) (ψ : ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    ∫ x, (χ x*(f' (√N*(Φ x-ψ))*along V Φ x+f (√N*(Φ x-ψ))*((√N)⁻¹*(δ x+along V l x)))+f (√N*(Φ x-ψ))*((√N)⁻¹*along V χ x)) ∂posterior P₀ l = 0 := by
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have hd : IsDivergence (posterior P₀ l) V fun x => δ x+along V l x := (h.divergence.tilt h.likelihood (continuous_along h.field h.likelihood)).smul _
  have hf₁ : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr ⟨fun x => (hf x).differentiableAt,by rwa [show deriv f = f' from funext fun x => (hf x).deriv]⟩
  have hf₂ : ContMDiff I 𝓘(ℝ,ℝ) 1 fun x => f (√N*(Φ x-ψ)) :=
    (hf₁.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp_contMDiff h.functional
  have h₁ := hd.parts (fun x => χ x*f (√N*(Φ x-ψ))) (contMDiff_mul h.cutoff hf₂) h.compact.mul_right
  have h₂ : ∫ x, (χ x*(f' (√N*(Φ x-ψ))*along V Φ x+f (√N*(Φ x-ψ))*((√N)⁻¹*(δ x+along V l x)))+f (√N*(Φ x-ψ))*((√N)⁻¹*along V χ x)) ∂posterior P₀ l
      = (√N)⁻¹*∫ x, (along V (fun x => χ x*f (√N*(Φ x-ψ))) x+χ x*f (√N*(Φ x-ψ))*(δ x+along V l x)) ∂posterior P₀ l := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₃ : HasDerivAt (fun y => f (√N*(y-ψ))) (f' (√N*(Φ x-ψ))*√N) (Φ x) := by
      have h₄ : HasDerivAt (fun y => √N*(y-ψ)) √N (Φ x) := by simpa using ((hasDerivAt_id (Φ x)).sub_const ψ).const_mul √N
      exact (hf (√N*(Φ x-ψ))).comp (Φ x) h₄
    simp only
    rw [along_mul h.cutoff hf₂,along_comp h.functional x h₃]
    field_simp
    ring
  rw [h₂,h₁,mul_zero]

/-- **The identity of Stein's method for the posterior law.** -/
theorem Setting.identity (h : Setting P₀ V δ l Φ χ) (hN : 0 < N) (ψ : ℝ) :
    SteinBound.Identity (posterior P₀ l) (fun x => √N*(Φ x-ψ)) χ (along V Φ) (fun x => (√N)⁻¹*(δ x+along V l x)) (fun x => (√N)⁻¹*along V χ x) := by
  have := h.proper.isProbabilityMeasure
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have c₁ := continuous_along h.field h.likelihood
  have c₂ := continuous_along h.field h.functional
  have c₃ := continuous_along h.field h.cutoff
  have hd : IsDivergence (posterior P₀ l) V fun x => δ x+along V l x := (h.divergence.tilt h.likelihood c₁).smul _
  have cZ : Continuous fun x => √N*(Φ x-ψ) := continuous_const.mul (h.functional.continuous.sub continuous_const)
  have hi {g : M → ℝ} (hg : Continuous g) : Integrable (fun x => χ x*g x) (posterior P₀ l) := (h.cutoff.continuous.mul hg).integrable_of_hasCompactSupport h.compact.mul_right
  have hb : HasCompactSupport (along V χ) := h.compact.mono' fun x hx => by_contra fun h₁ => hx (along_support x h₁)
  refine ⟨cZ.measurable,h.cutoff.continuous.measurable,h.nonneg,h.le_one,hi c₂,
      hi (cZ.add (continuous_const.mul hd.continuous)),hi
        cZ,(c₃.integrable_of_hasCompactSupport hb).const_mul _,fun f f' hf hc _ _ => h.parts_eq_zero
          hN ψ hf hc⟩

/-- **Lemma 1 of the paper** for measurable functions that are bounded by one. -/
theorem Setting.gap_posterior_gaussian_le_integral (h : Setting P₀ V δ l Φ χ) (hN : 0 < N)
    (hσ : 0 < σ) (ψ : ℝ) :
    gap ((posterior P₀ l).map fun x => √N*(Φ x-ψ)) (gaussianReal 0 (Real.toNNReal (σ^2))) ≤
      σ⁻¹*√(2*Real.pi*N)*∫ x, χ x*abs (Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) ∂posterior P₀ l+4*(σ^2)⁻¹*∫ x, χ x*abs (σ^2-along V Φ x) ∂posterior P₀ l
        +σ⁻¹*√(2*Real.pi/N)*boundary P₀ V l χ+2*outside P₀ l χ := by
  have := h.proper.isProbabilityMeasure
  have hi := h.identity hN ψ
  have : IsProbabilityMeasure ((posterior P₀ l).map fun x => √N*(Φ x-ψ)) := (Measure.isProbabilityMeasure_map_iff hi.measurable.aemeasurable).mpr inferInstance
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have hs₂ : √N*√N = N := Real.mul_self_sqrt hN.le
  have e₁ : ∫ x, χ x*abs (√N*(Φ x-ψ)+(√N)⁻¹*(δ x+along V l x)) ∂posterior P₀ l = √N*∫ x, χ x*abs (Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) ∂posterior P₀ l := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₁ : √N*(Φ x-ψ)+(√N)⁻¹*(δ x+along V l x) = √N*(Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) := by
      have h₂ : (√N)⁻¹ = √N*N⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hN.ne',inv_mul_eq_iff_eq_mul₀ hs.ne',hs₂]
      rw [h₂]
      ring
    simp only
    rw [h₁,abs_mul,abs_of_pos hs]
    ring
  have e₂ : ∫ x, abs ((√N)⁻¹*along V χ x) ∂posterior P₀ l = (√N)⁻¹*boundary P₀ V l χ := by
    rw [boundary,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [abs_mul,abs_of_pos (inv_pos.mpr hs)]
  have e₃ : √(2*Real.pi*N) = √(2*Real.pi)*√N := Real.sqrt_mul (by positivity) N
  have e₄ : √(2*Real.pi/N) = √(2*Real.pi)*(√N)⁻¹ := by rw [Real.sqrt_div (by positivity),div_eq_mul_inv]
  have hc (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ x, abs (φ x) ≤ 1) := hi.bound_le hσ hφ hb
  rw [e₁,e₂] at hc
  have hr : σ⁻¹*√(2*Real.pi)*(√N*∫ x, χ x*abs (Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) ∂posterior P₀ l)+4*(σ^2)⁻¹*∫ x, χ x*abs (σ^2-along V Φ x) ∂posterior P₀ l+σ⁻¹*√(2*Real.pi)*((√N)⁻¹*boundary P₀ V l χ)+2*(1-∫ x, χ x ∂posterior P₀ l)
      = σ⁻¹*√(2*Real.pi*N)*∫ x, χ x*abs (Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) ∂posterior P₀ l+4*(σ^2)⁻¹*∫ x, χ x*abs (σ^2-along V Φ x) ∂posterior P₀ l+σ⁻¹*√(2*Real.pi/N)*boundary P₀ V l χ+2*outside P₀ l χ := by
    rw [e₃,e₄,outside]
    ring
  rw [hr] at hc
  refine gap_le ((abs_nonneg _).trans (hc 0 continuous_zero (by simp))) fun φ hφ hb => of_le
      (fun φ hφ hb => ?_) hφ hb
  rw [integral_map hi.measurable.aemeasurable hφ.aestronglyMeasurable]
  exact hc φ hφ hb

theorem Setting.outside_nonneg (h : Setting P₀ V δ l Φ χ) : 0 ≤ outside P₀ l χ ∧ outside P₀ l χ ≤ 1 := by
  have := h.proper.isProbabilityMeasure
  have h₁ : ∫ x, χ x ∂posterior P₀ l ≤ ∫ _, (1 : ℝ) ∂posterior P₀ l := integral_mono (h.cutoff.continuous.integrable_of_hasCompactSupport h.compact) (integrable_const 1) h.le_one
  have h₂ : 0 ≤ ∫ x, χ x ∂posterior P₀ l := integral_nonneg h.nonneg
  rw [integral_const,probReal_univ,one_smul] at h₁
  exact ⟨sub_nonneg.mpr h₁,by rw [outside]; linarith⟩

/-- The posterior mean of a product with the cutoff is at most the supremum on the support. -/
theorem Setting.mean_le (h : Setting P₀ V δ l Φ χ) {g : M → ℝ} (hg : Continuous g) : ∫ x, χ x*abs (g x) ∂posterior P₀ l ≤ supOn χ g := by
  have := h.proper.isProbabilityMeasure
  have h₁ : ∫ x, χ x*abs (g x) ∂posterior P₀ l ≤ ∫ _, supOn χ g ∂posterior P₀ l :=
    integral_mono ((h.cutoff.continuous.mul hg.abs).integrable_of_hasCompactSupport h.compact.mul_right) (integrable_const _) fun x => (le_supOn h.compact h.nonneg hg x).trans (mul_le_of_le_one_left (supOn_nonneg χ g) (h.le_one x))
  simpa using h₁

/-- **Theorem 1 of the paper**, first part. -/
theorem Setting.gap_posterior_gaussian_le (h : Setting P₀ V δ l Φ χ) (hN : 0 < N) (hσ : 0 < σ)
    (ψ : ℝ) :
    gap ((posterior P₀ l).map fun x => √N*(Φ x-ψ)) (gaussianReal 0 (Real.toNNReal (σ^2))) ≤
      4*(outside P₀ l χ+σ⁻¹*(boundary P₀ V l χ/√N)+σ⁻¹*√N*supOn χ (fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x)+(σ^2)⁻¹*supOn χ fun x => σ^2-along V Φ x) := by
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have c₁ := continuous_along h.field h.likelihood
  have c₂ := continuous_along h.field h.functional
  have h₁ := h.mean_le (g := fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) (((h.functional.continuous.add (continuous_const.mul c₁)).sub continuous_const).add (continuous_const.mul h.divergence.continuous))
  have h₂ := h.mean_le (g := fun x => σ^2-along V Φ x) (continuous_const.sub c₂)
  have hπ : √(2*Real.pi) ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_le_four])
  have e₃ : √(2*Real.pi*N) = √(2*Real.pi)*√N := Real.sqrt_mul (by positivity) N
  have e₄ : √(2*Real.pi/N) = √(2*Real.pi)/√N := Real.sqrt_div (by positivity) N
  refine (h.gap_posterior_gaussian_le_integral hN hσ ψ).trans ?_
  rw [e₃,e₄]
  set A₂ := supOn χ fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x
  have k₂ : 0 ≤ A₂ := supOn_nonneg _ _
  have k₁ : 0 ≤ boundary P₀ V l χ := boundary_nonneg
  have k₀ : 0 ≤ ∫ x, χ x*abs (Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) ∂posterior P₀ l := integral_nonneg fun x => mul_nonneg (h.nonneg x) (abs_nonneg _)
  have t₁ : σ⁻¹*(√(2*Real.pi)*√N)*∫ x, χ x*abs (Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) ∂posterior P₀ l ≤ σ⁻¹*(4*√N)*A₂ := by gcongr
  have t₂ : 4*(σ^2)⁻¹*∫ x, χ x*abs (σ^2-along V Φ x) ∂posterior P₀ l ≤ 4*(σ^2)⁻¹*supOn χ fun x => σ^2-along V Φ x := by gcongr
  have t₃ : σ⁻¹*(√(2*Real.pi)/√N)*boundary P₀ V l χ ≤ σ⁻¹*(4/√N)*boundary P₀ V l χ := by gcongr
  have t₄ := h.outside_nonneg.1
  calc _ ≤ σ⁻¹*(4*√N)*A₂+4*(σ^2)⁻¹*supOn χ (fun x => σ^2-along V Φ x)+σ⁻¹*(4/√N)*boundary P₀ V l χ+4*outside P₀ l χ := by linarith
    _ = _ := by ring

/-- **Theorem 1 of the paper**, second part, for the functional minus the scaled divergence. -/
theorem Setting.gap_corrected_posterior_gaussian_le (h : Setting P₀ V δ l Φ χ)
    (hδ : ContMDiff I 𝓘(ℝ,ℝ) 1 δ) (hN : 0 < N) (hσ : 0 < σ) (ψ : ℝ) :
    gap ((posterior P₀ l).map fun x => √N*(Φ x-N⁻¹*δ x-ψ)) (gaussianReal 0 (Real.toNNReal (σ^2))) ≤
      4*(outside P₀ l χ+σ⁻¹*(boundary P₀ V l χ/√N)+σ⁻¹*√N*supOn χ (fun x => Φ x+N⁻¹*along V l x-ψ)+(σ^2)⁻¹*supOn χ fun x => σ^2-along V Φ x+N⁻¹*along V δ x) := by
  have h₁ := (h.corrected hδ N).gap_posterior_gaussian_le hN hσ ψ
  have h₂ : (fun x => Φ x-N⁻¹*δ x+N⁻¹*along V l x-ψ+N⁻¹*δ x) = fun x => Φ x+N⁻¹*along V l x-ψ := funext fun x => by ring
  have h₃ : (fun x => σ^2-along V (fun x => Φ x-N⁻¹*δ x) x) = fun x => σ^2-along V Φ x+N⁻¹*along V δ x := funext fun x => by
    rw [along_sub_mul h.functional hδ]
    ring
  rwa [h₂,h₃] at h₁

/-- The gradient of a function with respect to a family of bilinear forms, such as a Riemannian metric or the Fisher information metric. -/
def IsGradient (G : ∀ x : M, TangentSpace I x → TangentSpace I x → ℝ) (Φ : M → ℝ) (V : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ x w, G x (V x) w = (mfderiv I 𝓘(ℝ,ℝ) Φ x : TangentSpace I x → ℝ) w

/-- **Corollary 1 of the paper.** The field is the gradient of the functional, and its divergence with respect to the prior measure is the weighted Laplacian of the functional. -/
theorem Setting.gap_posterior_gaussian_le_of_isGradient
    {G : ∀ x : M, TangentSpace I x → TangentSpace I x → ℝ} (h : Setting P₀ V δ l Φ χ)
      (hV : IsGradient G Φ V) (hN : 0 < N) (hσ : 0 < σ) (ψ : ℝ) :
    gap ((posterior P₀ l).map fun x => √N*(Φ x-ψ)) (gaussianReal 0 (Real.toNNReal (σ^2))) ≤
      4*(outside P₀ l χ+σ⁻¹*(boundary P₀ V l χ/√N)+σ⁻¹*√N*supOn χ (fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x)+(σ^2)⁻¹*supOn χ fun x => σ^2-G x (V x) (V x)) := by
  have h₁ : (fun x => σ^2-G x (V x) (V x)) = fun x => σ^2-along V Φ x := funext fun x => by rw [hV x (V x),along]
  rw [h₁]
  exact h.gap_posterior_gaussian_le hN hσ ψ

/-- The bound with the printed factor for the boundary term. -/
theorem Setting.boundary_div_le_div_one_sub_outside (h : Setting P₀ V δ l Φ χ)
    (h₁ : outside P₀ l χ < 1) (hN : 0 < N) : boundary P₀ V l χ/√N ≤
      boundary P₀ V l χ/(√N*(1-outside P₀ l χ)) :=
  div_le_div_of_nonneg_left boundary_nonneg (mul_pos (Real.sqrt_pos.mpr hN) (sub_pos.mpr h₁)) (mul_le_of_le_one_right (Real.sqrt_nonneg N) (by linarith [h.outside_nonneg.1]))

omit [MeasurableSpace M] [IsManifold I 1 M] [OpensMeasurableSpace M] [TopologicalSpace M] [ChartedSpace H M] in
/-- A bound by four terms that converge to zero in outer probability. -/
theorem tendsto_of_terms {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {Q : ∀ n, Measure (X n)} {D a b c d : ∀ n, X n → ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂Q n, D n x ≤ 4*(a n x+s*b n x+s*c n x+s^2*d n x))
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < a n x}) atTop (𝓝 0)) (hb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < b n x}) atTop (𝓝 0))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < c n x}) atTop (𝓝 0)) (hd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < d n x}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < D n x}) atTop (𝓝 0) := by
  have h₁ := (((ha (ε/16) (by positivity)).add (hb (s⁻¹*(ε/16)) (by positivity))).add (hc (s⁻¹*(ε/16)) (by positivity))).add (hd ((s^2)⁻¹*(ε/16)) (by positivity))
  simp only [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _))
  filter_upwards [hn] with x hx h₂
  by_contra h₃
  have h₄ := not_or.mp h₃
  have h₅ := not_or.mp h₄.1
  have h₆ := not_or.mp h₅.1
  have k₁ : a n x ≤ ε/16 := not_lt.mp h₆.1
  have k₂ : s*b n x ≤ ε/16 := (le_inv_mul_iff₀ hs).mp (not_lt.mp h₆.2)
  have k₃ : s*c n x ≤ ε/16 := (le_inv_mul_iff₀ hs).mp (not_lt.mp h₅.2)
  have k₄ : s^2*d n x ≤ ε/16 := (le_inv_mul_iff₀ (by positivity)).mp (not_lt.mp h₄.2)
  have h₇ : ε < D n x := h₂
  linarith

section Limits
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] {H : ℕ → Type*} [∀ n, TopologicalSpace (H n)] {I : ∀ n, ModelWithCorners ℝ (E n) (H n)} {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace (H n) (M n)]
  [∀ n, MeasurableSpace (M n)] [∀ n, IsManifold (I n) 1 (M n)] [∀ n, OpensMeasurableSpace (M n)] {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {Q : ∀ n, Measure (X n)}
  {P₀ : ∀ n, Measure (M n)} {V : ∀ n, X n → ∀ x : M n, TangentSpace (I n) x} {δ l Φ χ : ∀ n, X n → M n → ℝ} {ψ : ∀ n, X n → ℝ} {σ : ℝ}

/-- **The Bernstein–von Mises theorem of the paper**, first part. The model, the parameter space, and the prior measure may depend on the sample size, and all functions and the field may also depend on the data. -/
theorem bernstein_von_mises (h : ∀ n, ∀ᵐ x ∂Q n, Setting (P₀ n) (V n x) (δ n x) (l n x) (Φ n x) (χ n x)) (hσ : 0 < σ)
    (h₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < outside (P₀ n) (l n x) (χ n x)}) atTop (𝓝 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < boundary (P₀ n) (V n x) (l n x) (χ n x)/√(n : ℝ)}) atTop (𝓝 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Q n {x | ε < √(n : ℝ)*supOn (χ n x) fun θ => Φ n x θ+(n : ℝ)⁻¹*along (V n x) (l n x) θ-ψ n x+(n : ℝ)⁻¹*δ n x θ}) atTop (𝓝 0))
    (h₃ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < supOn (χ n x) fun θ => σ^2-along (V n x) (Φ n x) θ}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Q n {x | ε < gap ((posterior (P₀ n) (l n x)).map fun θ => √(n : ℝ)*(Φ n x θ-ψ n x)) (gaussianReal 0 (Real.toNNReal (σ^2)))}) atTop (𝓝 0) := by
  refine tendsto_of_terms (inv_pos.mpr hσ) ?_ h₀ h₁ h₂ h₃ hε
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [h n] with x hx
  refine (hx.gap_posterior_gaussian_le (Nat.cast_pos.mpr hn) hσ (ψ n x)).trans (le_of_eq ?_)
  rw [inv_pow]
  ring

/-- **The Bernstein–von Mises theorem of the paper**, second part, for the functional minus the scaled divergence. -/
theorem bernstein_von_mises_corrected (h : ∀ n, ∀ᵐ x ∂Q n, Setting (P₀ n) (V n x) (δ n x) (l n x) (Φ n x) (χ n x)) (hδ : ∀ n, ∀ᵐ x ∂Q n, ContMDiff (I n) 𝓘(ℝ,ℝ) 1 (δ n x)) (hσ : 0 < σ)
    (h₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < outside (P₀ n) (l n x) (χ n x)}) atTop (𝓝 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < boundary (P₀ n) (V n x) (l n x) (χ n x)/√(n : ℝ)}) atTop (𝓝 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Q n {x | ε < √(n : ℝ)*supOn (χ n x) fun θ => Φ n x θ+(n : ℝ)⁻¹*along (V n x) (l n x) θ-ψ n x}) atTop (𝓝 0))
    (h₃ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < supOn (χ n x) fun θ => σ^2-along (V n x) (Φ n x) θ+(n : ℝ)⁻¹*along (V n x) (δ n x) θ}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Q n {x | ε < gap ((posterior (P₀ n) (l n x)).map fun θ => √(n : ℝ)*(Φ n x θ-(n : ℝ)⁻¹*δ n x θ-ψ n x)) (gaussianReal 0 (Real.toNNReal (σ^2)))}) atTop (𝓝 0) := by
  refine tendsto_of_terms (inv_pos.mpr hσ) ?_ h₀ h₁ h₂ h₃ hε
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [h n,hδ n] with x hx hx'
  refine (hx.gap_corrected_posterior_gaussian_le hx' (Nat.cast_pos.mpr hn) hσ (ψ n x)).trans
      (le_of_eq ?_)
  rw [inv_pow]
  ring

/-- **The Bernstein–von Mises theorem of the paper** for a gradient field, Corollary 1. -/
theorem bernstein_von_mises_gradient {G : ∀ n, X n → ∀ x : M n, TangentSpace (I n) x → TangentSpace (I n) x → ℝ} (h : ∀ n, ∀ᵐ x ∂Q n, Setting (P₀ n) (V n x) (δ n x) (l n x) (Φ n x) (χ n x)) (hV : ∀ n, ∀ᵐ x ∂Q n, IsGradient (G n x) (Φ n x) (V n x)) (hσ : 0 < σ)
    (h₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < outside (P₀ n) (l n x) (χ n x)}) atTop (𝓝 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < boundary (P₀ n) (V n x) (l n x) (χ n x)/√(n : ℝ)}) atTop (𝓝 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Q n {x | ε < √(n : ℝ)*supOn (χ n x) fun θ => Φ n x θ+(n : ℝ)⁻¹*along (V n x) (l n x) θ-ψ n x+(n : ℝ)⁻¹*δ n x θ}) atTop (𝓝 0))
    (h₃ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < supOn (χ n x) fun θ => σ^2-G n x θ (V n x θ) (V n x θ)}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Q n {x | ε < gap ((posterior (P₀ n) (l n x)).map fun θ => √(n : ℝ)*(Φ n x θ-ψ n x)) (gaussianReal 0 (Real.toNNReal (σ^2)))}) atTop (𝓝 0) := by
  refine tendsto_of_terms (inv_pos.mpr hσ) ?_ h₀ h₁ h₂ h₃ hε
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [h n,hV n] with x hx hx'
  refine (hx.gap_posterior_gaussian_le_of_isGradient hx' (Nat.cast_pos.mpr hn) hσ (ψ n x)).trans
      (le_of_eq ?_)
  rw [inv_pow]
  ring

omit [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] [∀ n, TopologicalSpace (H n)] [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace (H n) (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, IsManifold (I n) 1 (M n)] [∀ n, OpensMeasurableSpace (M n)] in
/-- The three limits hold for the bounded Lipschitz distance, as in Definition 1 of the paper. -/
theorem bernstein_von_mises_boundedLipschitz {ν : ∀ n, X n → Measure ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] (hν : ∀ n, ∀ᵐ x ∂Q n, IsFiniteMeasure (ν n x))
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < gap (ν n x) κ}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < lipschitzGap (ν n x) κ}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [hν n] with x hx h₁
  exact lt_of_lt_of_le h₁ lipschitzGap_le

end Limits

end NonparametricBayes.SteinTheorem
end

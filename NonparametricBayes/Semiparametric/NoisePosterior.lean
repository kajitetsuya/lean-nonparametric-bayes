/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CameronMartin
public import NonparametricBayes.Semiparametric.NoiseLikelihood
public import NonparametricBayes.Semiparametric.ShiftedEvidence
public import NonparametricBayes.Semiparametric.MatchedUpdate
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Posterior limits for linear inverse problems
Giordano and Kekkonen, arXiv:1811.04058v4, Theorem 2, PDF p. 5. The forward map takes values in the square summable sequences, which hold the coordinates of a separable Hilbert space. The data are given by the standardized noise. The prior is a centered Gaussian measure on a separable Banach space. The small ball condition concerns only the forward image of the truth, and it is weaker than Condition 1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open WhiteNoise FractionalPosterior

/-- The space of square-summable real sequences. -/
abbrev Coord := lp (fun _ : ℕ => ℝ) 2

theorem hasSum_sq (a : Coord) : HasSum (fun i => a i^2) (‖a‖^2) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) a a
  rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun i => by simp [sq]

theorem tsum_eq_inner (a b : Coord) : ∑' i, a i*b i = inner ℝ a b := by
  rw [← (lp.hasSum_inner (𝕜 := ℝ) a b).tsum_eq]
  exact tsum_congr fun i => by simp [mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : E →L[ℝ] Coord) (θ : E) (ε : ℝ)

/-- The standardized shift of the observation at the parameter `x` relative to the truth `θ`. -/
def shiftAt (x : E) : Coord := ε⁻¹ • A (x-θ)

/-- The likelihood ratio of `x` relative to the truth `θ`, as a function of the noise. -/
def noiseWeight (z : ℕ → ℝ) (x : E) : ℝ≥0∞ := ENNReal.ofReal (exp (noiseScore (shiftAt A θ ε x) z))

/-- The scaled error of the functional `x ↦ -⟪A x,A h⟫` about the efficient estimator. -/
def scaledError (h : E) (z : ℕ → ℝ) (x : E) : ℝ :=
  linearSeries (A h) z-inner ℝ (shiftAt A θ ε x) (A h)

theorem noise_score_eq (a : Coord) (z : ℕ → ℝ) : noiseScore a z = linearSeries a z-‖a‖^2/2 := by
  rw [noiseScore,(hasSum_sq a).tsum_eq]

omit [MeasurableSpace E] [BorelSpace E] in
theorem shiftAt_continuous : Continuous (shiftAt A θ ε) := by unfold shiftAt;fun_prop

theorem noise_weight_measurable [SecondCountableTopology E] :
    Measurable (Function.uncurry (noiseWeight A θ ε)) := by
  have hc (i : ℕ) : Continuous fun x => (shiftAt A θ ε x) i :=
    ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous).comp (shiftAt_continuous A θ ε)
  have h₁ : Measurable fun q : (ℕ → ℝ) × E => linearSeries (shiftAt A θ ε q.2) q.1 := by
    refine ordered_measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    exact ((hc i).measurable.comp measurable_snd).mul ((measurable_pi_apply i).comp measurable_fst)
  have h₂ : Measurable fun q : (ℕ → ℝ) × E => ‖shiftAt A θ ε q.2‖^2/2 :=
    ((((shiftAt_continuous A θ ε).norm.pow 2).div_const 2).measurable).comp measurable_snd
  have h₃ : Function.uncurry (noiseWeight A θ ε) = fun q : (ℕ → ℝ) × E =>
      ENNReal.ofReal (exp (linearSeries (shiftAt A θ ε q.2) q.1-‖shiftAt A θ ε q.2‖^2/2)) :=
    funext fun q => by rw [Function.uncurry,noiseWeight,noise_score_eq]
  rw [h₃]
  exact (measurable_exp.comp (h₁.sub h₂)).ennreal_ofReal

omit [MeasurableSpace E] [BorelSpace E] in
theorem noise_weight_pos (z : ℕ → ℝ) (x : E) : 0 < noiseWeight A θ ε z x :=
  ENNReal.ofReal_pos.mpr (exp_pos _)

theorem measurable_noiseWeight [SecondCountableTopology E] (z : ℕ → ℝ) :
    Measurable (noiseWeight A θ ε z) :=
  (noise_weight_measurable A θ ε).of_uncurry_left

theorem scaled_error_measurable [SecondCountableTopology E] (h : E) :
    Measurable (Function.uncurry (scaledError A θ ε h)) := by
  have h₁ : Measurable fun q : (ℕ → ℝ) × E => linearSeries (A h) q.1 :=
    (measurable_linearSeries _).comp measurable_fst
  have h₂ : Measurable fun q : (ℕ → ℝ) × E => (inner ℝ (shiftAt A θ ε q.2) (A h) : ℝ) :=
    ((shiftAt_continuous A θ ε).inner continuous_const).measurable.comp measurable_snd
  exact h₁.sub h₂

theorem measurable_scaledError [SecondCountableTopology E] (h : E) (z : ℕ → ℝ) :
    Measurable (scaledError A θ ε h z) :=
  (scaled_error_measurable A θ ε h).of_uncurry_left

omit [MeasurableSpace E] [BorelSpace E] in
theorem lintegral_noise_eq_one (x : E) : ∫⁻ z, noiseWeight A θ ε z x ∂noise = 1 := by
  have h := congrArg (fun P : Measure (ℕ → ℝ) => P univ)
    (withDensity_noise_eq_sequenceLaw (hasSum_sq (shiftAt A θ ε x)).summable)
  simp only [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,measure_univ] at h
  exact h

theorem linear_square (a : Coord) :
    noise.map (linearSeries a) = gaussianReal 0 (‖a‖^2).toNNReal ∧
    ∫⁻ z, ENNReal.ofReal (linearSeries a z^2) ∂noise = ENNReal.ofReal (‖a‖^2) := by
  have h := (noise_series (hasSum_sq a).summable).2
  rw [(hasSum_sq a).tsum_eq] at h
  refine ⟨h,?_⟩
  have hs : ∫ x, x^2 ∂gaussianReal 0 (‖a‖^2).toNNReal = ‖a‖^2 := by
    have := variance_id_gaussianReal (μ := 0) (v := (‖a‖^2).toNNReal)
    rw [variance_eq_integral (by fun_prop)] at this
    simp only [id,integral_id_gaussianReal,sub_zero,coe_toNNReal _ (sq_nonneg ‖a‖)] at this
    exact this
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 (‖a‖^2).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (x^2)) (by fun_prop) (measurable_linearSeries _),
    h,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg x),hs]

omit [MeasurableSpace E] [BorelSpace E] in
theorem logWeightBudget_noise (x : E) {r : ℝ} (hx : ‖shiftAt A θ ε x‖^2 ≤ r) :
    LogWeightBudget noise (fun z => noiseWeight A θ ε z x) (r/2) (ENNReal.ofReal r) := by
  let a := shiftAt A θ ε x
  refine ⟨fun z => ‖a‖^2/2-linearSeries a z,‖a‖^2/2,(measurable_linearSeries _).const_sub _,
    by change ‖shiftAt A θ ε x‖^2/2 ≤ _;linarith,ae_of_all _ fun z => ?_,?_⟩
  · dsimp only
    rw [noiseWeight,noise_score_eq,neg_sub]
  · have he (z : ℕ → ℝ) : (‖a‖^2/2-linearSeries a z-‖a‖^2/2)^2 = linearSeries a z^2 := by ring
    simp_rw [he]
    rw [(linear_square a).2]
    exact ENNReal.ofReal_le_ofReal hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- The matched identity behind the normal limit. -/
theorem ae_noiseWeight_mul_expo_eq (hε : ε ≠ 0) (h x : E) (t : ℝ) : ∀ᵐ z ∂noise,
    noiseWeight A θ ε z x*expo t (scaledError A θ ε h z x) =
      ENNReal.ofReal (exp (‖A h‖^2*t^2/2))*noiseWeight A θ ε z (x+(t*ε) • h) := by
  let a := shiftAt A θ ε x
  let c := A h
  have hs : shiftAt A θ ε (x+(t*ε) • h) = a+t • c := by
    simp only [shiftAt,a,c,add_sub_right_comm,map_add,map_smul,smul_add,smul_smul]
    congr 2
    field_simp
  filter_upwards [(noise_series (hasSum_sq a).summable).1,
    (noise_series (hasSum_sq c).summable).1] with z ha hc
  have hl : linearSeries (a+t • c : Coord) z = linearSeries a z+t*linearSeries c z := by
    refine sumsTo.ordered_eq ?_
    convert ha.add (hc.scale t) using 2 with i
    simp only [FunLike.coe_add,FunLike.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [noiseWeight,noiseWeight,expo,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,noise_score_eq,noise_score_eq,hs,hl,scaledError]
  congr 2
  have hn : ‖a+t • c‖^2 = ‖a‖^2+2*(t*inner ℝ a c)+t^2*‖c‖^2 := by
    rw [norm_add_sq_real,inner_smul_right,norm_smul,mul_pow,norm_eq_abs,sq_abs]
  rw [hn]
  change linearSeries a z-‖a‖^2/2+t*(linearSeries c z-inner ℝ a c) = _
  ring

attribute [local irreducible] noiseWeight scaledError

variable {A θ} {μ : Measure E} [IsProbabilityMeasure μ] [SecondCountableTopology E]
    {ι : Type*} {l : Filter ι} {e : ι → ℝ}

theorem tendsto_exp_scale (he : Tendsto e l (𝓝[>] 0)) {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Tendsto (fun i => ENNReal.ofReal (exp (-(β/e i^2)+a))) l (𝓝 0) := by
  have h₁ : Tendsto (fun i => e i^2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(tendsto_nhdsWithin_iff.mp he).2.mono fun i hi => pow_pos hi 2⟩
    simpa using (tendsto_nhdsWithin_iff.mp he).1.pow 2
  have h₂ : Tendsto (fun i => β/e i^2) l atTop := by
    simp only [div_eq_mul_inv]
    exact h₁.inv_tendsto_nhdsGT_zero.const_mul_atTop hβ
  have h₃ := tendsto_exp_atBot.comp (tendsto_atBot_add_const_right l a (tendsto_neg_atTop_atBot.comp h₂))
  simpa using ENNReal.tendsto_ofReal h₃

/-- The evidence exceeds every exponentially small level of order `ε⁻²`. -/
theorem tendsto_measure_noise_setOf_le (he : Tendsto e l (𝓝[>] 0))
    (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun i => noise {z | ∫⁻ x, noiseWeight A θ (e i) z x ∂μ ≤
      ENNReal.ofReal (exp (-(β/e i^2)))}) l (𝓝 0) := by
  have h₀ : 0 < √(β/2) := sqrt_pos.mpr (by linarith)
  let W := {x | ‖A (x-θ)‖ < √(β/2)}
  have hW : MeasurableSet W := measurableSet_lt
    (A.continuous.comp (continuous_id.sub continuous_const)).norm.measurable measurable_const
  have hp : ∀ᶠ i in l, 0 < e i := (tendsto_nhdsWithin_iff.mp he).2
  have h₁ : Tendsto (fun i => ENNReal.ofReal (8/β*e i^2)) l (𝓝 0) := by
    have := ((tendsto_nhdsWithin_iff.mp he).1.pow 2).const_mul (8/β)
    simpa using ENNReal.tendsto_ofReal this
  have h₂ :=
      (tendsto_exp_scale he (half_pos hβ) 0).eventually
        (gt_mem_nhds (pos_iff_ne_zero.mpr (hb _ h₀)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => bot_le) ?_
  filter_upwards [hp,h₂] with i hi hj
  have hi' : 0 < e i^2 := pow_pos hi 2
  have hx (x : E) (hx : x ∈ W) : ‖shiftAt A θ (e i) x‖^2 ≤ β/2/e i^2 := by
    have h₃ : ‖A (x-θ)‖^2 ≤ β/2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hx) 2
      rwa [sq_sqrt (by linarith)] at this
    rw [shiftAt,norm_smul,mul_pow,norm_inv,norm_eq_abs,inv_pow,sq_abs,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right h₃ hi'.le
  have hd : 0 < β/4/e i^2 := by positivity
  have h := log_weight_evidence_le (noise_weight_measurable A θ (e i)) hW (hb _ h₀) hd
    fun x hx' => logWeightBudget_noise A θ (e i) x (hx x hx')
  refine (measure_mono fun z hz => ?_).trans (h.trans_eq ?_)
  · have hz' : ∫⁻ x, noiseWeight A θ (e i) z x ∂μ ≤ ENNReal.ofReal (exp (-(β/e i^2))) := hz
    refine hz'.trans ?_
    have h₄ : exp (-(β/e i^2)) = exp (-(β/2/e i^2/2+β/4/e i^2))*exp (-(β/2/e i^2)+0) := by
      rw [← exp_add]
      congr 1
      ring
    rw [h₄,ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul_right hj.le _
  · rw [← ENNReal.ofReal_div_of_pos (pow_pos hd 2)]
    congr 1
    field_simp
    ring

variable [CompleteSpace E] [IsGaussian μ] {h : E} {f : E → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Moving the prior by a small multiple of an admissible direction does not change the evidence. -/
theorem tendsto_shifted_evidence (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0) (t : ℝ) :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => ratioMass μ univ
      (fun x => noiseWeight A θ (e q.1) q.2 (x+(t*e q.1) • h)) (noiseWeight A θ (e q.1) q.2))
      (outerLimit l fun _ => noise) (𝓝 1) := by
  have hm (i : ι) : Measurable fun x : E => x+(t*e i) • h := by fun_prop
  have (i : ι) := isProbabilityMeasure_map μ (hm i).aemeasurable
  have key := tendsto_evidence_ratio (l := l) (P := fun _ => noise) (ρ := fun _ => μ)
    (ν := fun i => μ.map fun x => x+(t*e i) • h) (w := fun i => noiseWeight A θ (e i))
    (fun i => noise_weight_measurable A θ (e i))
      (fun i x => (lintegral_noise_eq_one A θ (e i) x).le) ?_
  · refine key.congr fun q => ?_
    rw [ratioMass,Measure.restrict_univ,
        lintegral_map (measurable_noiseWeight A θ (e q.1) q.2) (hm q.1)]
  intro b hb'
  let s := t^2*shiftEnergy μ f
  have h₀ : 0 ≤ s := mul_nonneg (sq_nonneg _) (shiftEnergy_nonneg _ _)
  let κ := b/(s+1)
  have hκ : 0 < κ := by positivity
  have hκ' : κ*s ≤ b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have hp : ∀ᶠ i in l, 0 < e i := (tendsto_nhdsWithin_iff.mp he).2
  refine ⟨fun i => ENNReal.ofReal (exp (-(κ*b/4/e i^2))),
    fun i => shiftTail (shiftEnergy μ ((t*e i) • f)) b (κ/e i^2),.of_forall fun i =>
      ⟨(ENNReal.ofReal_pos.mpr (exp_pos _)).ne',ENNReal.ofReal_ne_top⟩,.of_forall fun i => ?_,
      tendsto_measure_noise_setOf_le he hb (by positivity),?_⟩
  · exact (hs.smul (t*e i)).exists_compare hc b (by positivity)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_scale he (show 0 < κ*b/4 by positivity) (b/2)) (.of_forall fun _ => bot_le) ?_
    filter_upwards [hp] with i hi
    have hi' : 0 < e i^2 := pow_pos hi 2
    rw [shiftTail,← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    have h₀ : shiftEnergy μ ((t*e i) • f) = (t*e i)^2*shiftEnergy μ f := shiftEnergy_smul _
    rw [h₀]
    have h₁ : -(κ/e i^2*b)+κ/e i^2*(1+κ/e i^2)*((t*e i)^2*shiftEnergy μ f)/2-(-(κ*b/4/e i^2)) =
        -(3*(κ*b)/4/e i^2)+κ*s/2+κ*(κ*s)/2/e i^2 := by
      simp only [s]
      field_simp
      ring
    have h₂ : κ*(κ*s)/2/e i^2 ≤ κ*b/2/e i^2 := by gcongr
    rw [h₁]
    have h₃ : -(3*(κ*b)/4/e i^2)+κ*b/2/e i^2 = -(κ*b/4/e i^2) := by ring
    linarith

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
theorem matched_ae {ε : ℝ} (hε : ε ≠ 0) (h : E) (t : ℝ) : ∀ᵐ z ∂noise,
    matched μ univ (noiseWeight A θ ε z) (fun x => noiseWeight A θ ε z (x+(t*ε) • h))
      (scaledError A θ ε h z) t (((‖A h‖^2).toNNReal:ℝ)*t^2/2) 0 := by
  have hg : Measurable (Function.uncurry fun z x => noiseWeight A θ ε z (x+(t*ε) • h)) :=
    (noise_weight_measurable A θ ε).comp (measurable_fst.prodMk (measurable_snd.add_const _))
  exact almost_matched (noise_weight_measurable A θ ε) hg (scaled_error_measurable A θ ε h)
    (by rw [coe_toNNReal _ (sq_nonneg _)]) fun x => ae_noiseWeight_mul_expo_eq A θ ε hε h x t

omit [CompleteSpace E] [IsGaussian μ] in
/-- The evidence is positive and finite for almost every noise. -/
theorem ae_lintegral_noiseWeight_mem_Ioo_zero (ε : ℝ) :
    ∀ᵐ z ∂noise, (∫⁻ x, noiseWeight A θ ε z x ∂μ) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hw := noise_weight_measurable A θ ε
  have hz : Measurable fun z => ∫⁻ x, noiseWeight A θ ε z x ∂μ := hw.lintegral_prod_right
  have h₁ : ∫⁻ z, ∫⁻ x, noiseWeight A θ ε z x ∂μ ∂noise ≠ ∞ := by
    rw [lintegral_lintegral_swap hw.aemeasurable]
    simp [lintegral_noise_eq_one]
  filter_upwards [ae_lt_top hz h₁] with z h₂
  refine ⟨(lintegral_pos_iff_support (measurable_noiseWeight A θ ε z)).mpr ?_,h₂⟩
  have h₃ : Function.support (noiseWeight A θ ε z) = univ :=
    eq_univ_of_forall fun x => (noise_weight_pos A θ ε z x).ne'
  rw [h₃,measure_univ]
  exact zero_lt_one

omit [IsProbabilityMeasure μ] in
/-- Theorem 2: the posterior law of the scaled error is asymptotically normal in probability. -/
theorem tendsto_posterior_normal (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (he : Tendsto e l (𝓝[>] 0)) (hb : ∀ r : ℝ, 0 < r → μ {x | ‖A (x-θ)‖ < r} ≠ 0)
    (F : (Σ _ : ι, ℕ → ℝ) → Measure E) [∀ q, IsProbabilityMeasure (F q)] :
    Tendsto (fun q : Σ _ : ι, ℕ → ℝ => law (weightedUpdate μ (noiseWeight A θ (e q.1) q.2) (F q))
      (measurable_scaledError A θ (e q.1) h q.2))
      (outerLimit l fun _ => noise) (𝓝 (centered (‖A h‖^2).toNNReal)) := by
  have hp : ∀ᶠ i in l, 0 < e i := (tendsto_nhdsWithin_iff.mp he).2
  exact tendsto_matched (P := fun _ => noise) (ρ := fun _ => μ)
      (w := fun i => noiseWeight A θ (e i))
    (g := fun t i z x => noiseWeight A θ (e i) z (x+(t*e i) • h))
    (f := fun i => scaledError A θ (e i) h) (fun i z => measurable_noiseWeight A θ (e i) z)
    (fun i z => measurable_scaledError A θ (e i) h z)
      (.of_forall fun i => ae_lintegral_noiseWeight_mem_Ioo_zero (e i))
    (fun t => hp.mono fun i hi => matched_ae hi.ne' h t)
      (fun t => tendsto_shifted_evidence hc hs he hb t) F

end NonparametricBayes.InverseProblem

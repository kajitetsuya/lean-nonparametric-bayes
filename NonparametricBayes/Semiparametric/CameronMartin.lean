/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianTilt
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The Cameron–Martin theorem for a centered Gaussian measure
GV (2017), Lemma I.20, Proposition I.20, and Lemma 11.18, pp. 318 and 586–588. The shift need not come from a continuous functional. Its score is a limit in mean square of continuous functionals, and the density of the shifted measure is the exponential of the score with the usual correction.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

theorem isProbabilityMeasure_map {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → F} (hX : AEMeasurable X P) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,preimage_univ,measure_univ]⟩

section Limit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem tendsto_square {X : ℕ → Ω → ℝ} {f : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P) (hf : MemLp f 2 P)
    (h : Tendsto (fun n => eLpNorm (X n-f) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, X n x^2 ∂P) atTop (𝓝 (∫ x, f x^2 ∂P)) := by
  have he {g : Ω → ℝ} (hg : MemLp g 2 P) : ∫ x, g x^2 ∂P = ‖hg.toLp g‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp [hx,sq]
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX f hf).mpr h
  rw [he hf]
  exact ((ht.norm.pow 2)).congr fun n => (he (hX n)).symm

/-- A limit in mean square of centered Gaussian variables is centered Gaussian. -/
theorem gaussian_eq [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P)
    (hf : MemLp f 2 P)
    (hg : ∀ n, P.map (X n) = gaussianReal 0 (∫ x, X n x^2 ∂P).toNNReal)
    (h : Tendsto (fun n => eLpNorm (X n-f) 2 P) atTop (𝓝 0)) :
    P.map f = gaussianReal 0 (∫ x, f x^2 ∂P).toNNReal := by
  have hc (t : ℝ) {g : Ω → ℝ} (hg : AEMeasurable g P) :
      charFun (P.map g) t = ∫ x, Complex.exp (t*g x*Complex.I) ∂P := by
    rw [charFun_apply_real,integral_map hg (by fun_prop)]
  have := isProbabilityMeasure_map P hf.aestronglyMeasurable.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h).exists_seq_tendsto_ae
  have h₁ : Tendsto (fun n => charFun (P.map (X (s n))) t) atTop (𝓝 (charFun (P.map f) t)) := by
    rw [hc t hf.aestronglyMeasurable.aemeasurable]
    simp_rw [fun n => hc t (hX (s n)).aestronglyMeasurable.aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) (ha.mono fun x hx => ?_)
    · have := (hX (s n)).aestronglyMeasurable
      fun_prop
    · rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
    · have hx' := (Complex.continuous_ofReal.tendsto _).comp hx
      exact (Complex.continuous_exp.tendsto _).comp ((hx'.const_mul (t:ℂ)).mul_const Complex.I)
  refine tendsto_nhds_unique h₁ ?_
  simp_rw [hg,charFun_gaussianReal]
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp
    ((continuous_real_toNNReal.tendsto _).comp ((tendsto_square hX hf h).comp hs.tendsto_atTop)))
  exact (Complex.continuous_exp.tendsto _).comp
    (tendsto_const_nhds.sub ((h₂.mul_const _).div_const _))

end Limit

section Tilt
variable {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F] {X : Ω → F} {s : Ω → ℝ} {h : F} {e : ℝ}
    {V : StrongDual ℝ F → ℝ}

/-- A score is jointly Gaussian with `X`, has variance `e`, and has covariance `M h` with `M X`. -/
structure JointScore (P : Measure Ω) (X : Ω → F) (s : Ω → ℝ) (h : F) (e : ℝ)
    (V : StrongDual ℝ F → ℝ) : Prop where
  value : Measurable X
  score : Measurable s
  nonneg : ∀ (M : StrongDual ℝ F) (t : ℝ), 0 ≤ e+2*t*M h+t^2*V M
  law : ∀ (M : StrongDual ℝ F) (t : ℝ), P.map (fun ω => s ω+t*M (X ω)) = gaussianReal 0 (e+2*t*M h+t^2*V M).toNNReal
  marginal : ∀ M : StrongDual ℝ F, P.map (fun ω => M (X ω)) = gaussianReal 0 (V M).toNNReal
  variance : ∀ M, 0 ≤ V M

omit [IsProbabilityMeasure P] [SecondCountableTopology F] [CompleteSpace F] in
theorem JointScore.mgf_withDensity_eq_exp (hs : JointScore P X s h e V) (M : StrongDual ℝ F) (t : ℝ)
    :
    mgf (fun ω => M (X ω)) (P.withDensity fun ω => ENNReal.ofReal (exp (s ω-e/2))) t =
      exp (t*M h+V M*t^2/2) := by
  have hm : Measurable fun ω => ENNReal.ofReal (exp (s ω-e/2)) := by
    have := hs.score
    fun_prop
  have he (ω : Ω) : (ENNReal.ofReal (exp (s ω-e/2))).toReal • exp (t*M (X ω)) =
      exp (-(e/2))*exp (1*(s ω+t*M (X ω))) := by
    rw [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,← exp_add,← exp_add]
    congr 1
    ring
  have hl : HasLaw (fun ω => s ω+t*M (X ω)) (gaussianReal 0 (e+2*t*M h+t^2*V M).toNNReal) P :=
    ⟨(hs.score.add ((M.measurable.comp hs.value).const_mul t)).aemeasurable,hs.law M t⟩
  rw [mgf,integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [he]
  rw [integral_const_mul,← mgf,mgf_gaussianReal hl,coe_toNNReal _ (hs.nonneg M t),← exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure P] [SecondCountableTopology F] [CompleteSpace F] in
theorem JointScore.isProbabilityMeasure_withDensity_ofReal_exp (hs : JointScore P X s h e V) :
    IsProbabilityMeasure (P.withDensity fun ω => ENNReal.ofReal (exp (s ω-e/2))) := by
  have ht := hs.mgf_withDensity_eq_exp 0 0
  simp only [mgf,zero_mul,exp_zero,integral_const,smul_eq_mul,mul_one,mul_zero,zero_pow two_ne_zero,
    zero_div,add_zero] at ht
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp ht⟩

/-- Tilting by a jointly Gaussian score shifts the law of `X`. -/
theorem JointScore.tilt_law_eq (hs : JointScore P X s h e V) :
    (P.withDensity fun ω => ENNReal.ofReal (exp (s ω-e/2))).map X = P.map fun ω => X ω+h := by
  have := hs.isProbabilityMeasure_withDensity_ofReal_exp
  have hy : Measurable fun ω => X ω+h := hs.value.add_const h
  have := isProbabilityMeasure_map P hs.value.aemeasurable
  have := isProbabilityMeasure_map P hy.aemeasurable
  have := isProbabilityMeasure_map (P.withDensity fun ω => ENNReal.ofReal (exp (s ω-e/2)))
    hs.value.aemeasurable
  apply Measure.ext_of_charFunDual
  funext M
  have hmg : mgf (fun ω => M (X ω+h)) P =
      mgf (fun ω => M (X ω)) (P.withDensity fun ω => ENNReal.ofReal (exp (s ω-e/2))) := by
    funext t
    have hl : HasLaw (fun ω => M (X ω)) (gaussianReal 0 (V M).toNNReal) P :=
      ⟨(M.measurable.comp hs.value).aemeasurable,hs.marginal M⟩
    rw [hs.mgf_withDensity_eq_exp,mgf]
    have h' (ω : Ω) : exp (t*M (X ω+h)) = exp (t*M h)*exp (t*M (X ω)) := by
      rw [map_add,mul_add,add_comm,exp_add]
    simp_rw [h']
    rw [integral_const_mul,← mgf,mgf_gaussianReal hl,coe_toNNReal _ (hs.variance M),exp_add,exp_add,
      zero_mul,exp_zero,one_mul]
  have hi : integrableExpSet (fun ω => M (X ω+h)) P = univ := by
    ext t
    change Integrable (fun ω => exp (t*M (X ω+h))) P ↔ True
    rw [← mgf_pos_iff,hmg,hs.mgf_withDensity_eq_exp]
    exact iff_true_intro (exp_pos _)
  have hm : complexMGF (fun ω => M (X ω+h)) P =
      complexMGF (fun ω => M (X ω)) (P.withDensity fun ω => ENNReal.ofReal (exp (s ω-e/2))) :=
    funext fun z => eqOn_complexMGF_of_mgf hmg (show z.re ∈ interior
      (integrableExpSet (fun ω => M (X ω+h)) P) by rw [hi,interior_univ];trivial)
  have he := Measure.ext_of_complexMGF_eq (M.measurable.comp hy).aemeasurable
    (M.measurable.comp hs.value).aemeasurable hm
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,Measure.map_map M.measurable hy,
    Measure.map_map M.measurable hs.value]
  exact congrArg (fun ν => charFun ν 1) he.symm

end Tilt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {h k : E} {f g : E → ℝ}

/-- The score `f` of a shift `h`: a limit in mean square of continuous functionals whose covariance
with every continuous functional is its value at `h`. -/
structure ShiftScore (μ : Measure E) (h : E) (f : E → ℝ) : Prop where
  measurable : Measurable f
  square : MemLp f 2 μ
  limit : ∃ L : ℕ → StrongDual ℝ E, Tendsto (fun n => eLpNorm (⇑(L n)-f) 2 μ) atTop (𝓝 0)
  pairing : ∀ M : StrongDual ℝ E, M h = ∫ x, f x*M x ∂μ

/-- The squared norm of the shift. -/
def shiftEnergy (μ : Measure E) (f : E → ℝ) := ∫ x, f x^2 ∂μ

/-- The density of the shifted measure. -/
def shiftDensity (μ : Measure E) (f : E → ℝ) (x : E) :=
  ENNReal.ofReal (exp (f x-shiftEnergy μ f/2))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem shiftEnergy_nonneg (μ : Measure E) (f : E → ℝ) : 0 ≤ shiftEnergy μ f :=
  integral_nonneg fun _ => sq_nonneg _

omit [BorelSpace E] in
theorem ShiftScore.density_measurable (hs : ShiftScore μ h f) : Measurable (shiftDensity μ f) := by
  have := hs.measurable
  unfold shiftDensity
  fun_prop

theorem memLp_dual_square [IsGaussian μ] (M : StrongDual ℝ E) : MemLp M 2 μ :=
    IsGaussian.memLp_dual μ M 2 (by simp)

theorem ShiftScore.integral_sq_add_eq_shiftEnergy [IsGaussian μ] (hs : ShiftScore μ h f)
    (M : StrongDual ℝ E)
    (t : ℝ) : ∫ x, (f x+t*M x)^2 ∂μ = shiftEnergy μ f+2*t*M h+t^2*∫ x, M x^2 ∂μ := by
  have h₁ := hs.square.integrable_sq
  have h₂ : Integrable (fun x => f x*M x) μ := hs.square.integrable_mul (memLp_dual_square M)
  have h₃ := (memLp_dual_square (μ := μ) M).integrable_sq
  have he : (∫ x, (f x+t*M x)^2 ∂μ) = ∫ x, (f x^2+2*t*(f x*M x))+t^2*M x^2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  have h₄ : Integrable (fun x => f x^2+2*t*(f x*M x)) μ := h₁.add (h₂.const_mul _)
  rw [he,integral_add h₄ (h₃.const_mul _),integral_add h₁ (h₂.const_mul _),
    integral_const_mul,integral_const_mul,← hs.pairing,shiftEnergy]

variable [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]

theorem dual_law_eq (hc : (∫ x, x ∂μ) = 0) (M : StrongDual ℝ E) :
    μ.map M = gaussianReal 0 (∫ x, M x^2 ∂μ).toNNReal := by
  have h₀ : ∫ x, M x ∂μ = 0 := by rw [IsGaussian.integral_dual M,hc,map_zero]
  rw [IsGaussian.map_eq_gaussianReal M,h₀,variance_of_integral_eq_zero M.measurable.aemeasurable h₀]

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem ShiftScore.memLp_add_and_exists_tendsto_eLpNorm_sub_add (hs : ShiftScore μ h f)
    (M : StrongDual ℝ E) (t : ℝ) :
    MemLp (fun x => f x+t*M x) 2 μ ∧
    ∃ L : ℕ → StrongDual ℝ E, Tendsto (fun n => eLpNorm (⇑(L n)-fun x => f x+t*M x) 2 μ) atTop (𝓝 0) := by
  refine ⟨hs.square.add ((memLp_dual_square M).const_mul t),?_⟩
  obtain ⟨L,hL⟩ := hs.limit
  refine ⟨fun n => L n+t • M,hL.congr fun n => ?_⟩
  congr 1
  funext x
  simp

theorem ShiftScore.combination_law_eq (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f)
    (M : StrongDual ℝ E) (t : ℝ) :
    μ.map (fun x => f x+t*M x) =
      gaussianReal 0 (shiftEnergy μ f+2*t*M h+t^2*∫ x, M x^2 ∂μ).toNNReal := by
  obtain ⟨hm,L,hL⟩ := hs.memLp_add_and_exists_tendsto_eLpNorm_sub_add M t
  rw [gaussian_eq (fun n => memLp_dual_square (L n)) hm (fun n => dual_law_eq hc (L n)) hL,
    hs.integral_sq_add_eq_shiftEnergy]

theorem ShiftScore.score_law_eq (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f) :
    μ.map f = gaussianReal 0 (shiftEnergy μ f).toNNReal := by
  simpa using hs.combination_law_eq hc 0 0

theorem ShiftScore.jointScore_shiftEnergy (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f) :
    JointScore μ id f h (shiftEnergy μ f) fun M => ∫ x, M x^2 ∂μ where
  value := measurable_id
  score := hs.measurable
  nonneg M t :=
      (integral_nonneg fun _ => sq_nonneg _).trans_eq (hs.integral_sq_add_eq_shiftEnergy M t)
  law := hs.combination_law_eq hc
  marginal := dual_law_eq hc
  variance _ := integral_nonneg fun _ => sq_nonneg _

/-- The Cameron–Martin theorem. -/
theorem ShiftScore.map_add_eq_withDensity_shiftDensity (hc : (∫ x, x ∂μ) = 0)
    (hs : ShiftScore μ h f) :
    μ.map (fun x => x+h) = μ.withDensity (shiftDensity μ f) := by
  have := (hs.jointScore_shiftEnergy hc).tilt_law_eq
  rw [Measure.map_id] at this
  exact this.symm

/-- A covariance direction has the functional that generates it as its score. -/
theorem shiftScore_covDirection (L : StrongDual ℝ E) :
    ShiftScore μ (covDirection μ L) L where
  measurable := L.measurable
  square := memLp_dual_square L
  limit := ⟨fun _ => L,by simp⟩
  pairing M := by
    rw [covDirection,← M.integral_comp_comm (covDirection_integrable μ L)]
    simp [smul_eq_mul]

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ] in
theorem ShiftScore.smul (hs : ShiftScore μ h f) (c : ℝ) :
    ShiftScore μ (c • h) (fun x => c*f x) where
  measurable := hs.measurable.const_mul c
  square := hs.square.const_mul c
  limit := by
    obtain ⟨L,hL⟩ := hs.limit
    refine ⟨fun n => c • L n,?_⟩
    have he (n) : eLpNorm (⇑(c • L n)-fun x => c*f x) 2 μ = ‖c‖ₑ*eLpNorm (⇑(L n)-f) 2 μ := by
      rw [← eLpNorm_const_smul]
      congr 1
      funext x
      simp [mul_sub]
    simp_rw [he]
    simpa using ENNReal.Tendsto.const_mul hL (Or.inr eNorm_ne_top)
  pairing M := by simp_rw [map_smul,mul_assoc,integral_const_mul,← hs.pairing,smul_eq_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [IsGaussian μ] in
theorem shiftEnergy_smul (c : ℝ) : shiftEnergy μ (fun x => c*f x) = c^2*shiftEnergy μ f := by
  simp_rw [shiftEnergy,mul_pow,integral_const_mul]

/-- Every point on which the continuous functionals are bounded by their standard deviations has a
score, and the bound is the square root of its energy. -/
theorem exists_score {C : ℝ} (hC : 0 ≤ C)
    (h : E) (hb : ∀ M : StrongDual ℝ E, |M h| ≤ C*√(∫ x, M x^2 ∂μ)) :
    ∃ f, ShiftScore μ h f ∧ shiftEnergy μ f ≤ C^2 := by
  have hid : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by simp)
  let T : StrongDual ℝ E →ₗ[ℝ] Lp ℝ 2 μ := StrongDual.toLpₗ μ 2
  have hT (M) : T M = (memLp_dual_square M).toLp M := StrongDual.toLpₗ_apply hid M
  have hsq {g : E → ℝ} (hg : MemLp g 2 μ) : ∫ x, g x^2 ∂μ = ‖hg.toLp g‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp [hx,sq]
  have hn (M) : |M h| ≤ C*‖T M‖ := by
    refine (hb M).trans_eq ?_
    rw [hsq (memLp_dual_square M),sqrt_sq (norm_nonneg _),hT]
  let ev : StrongDual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ h).toLinearMap
  have hk : LinearMap.ker T ≤ LinearMap.ker ev := fun M hM => by
    have := hn M
    rw [LinearMap.mem_ker.mp hM,norm_zero,mul_zero] at this
    exact abs_nonpos_iff.mp this
  let φ : LinearMap.range T →ₗ[ℝ] ℝ :=
    ((LinearMap.ker T).liftQ ev hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hφ (M) : φ ⟨T M,LinearMap.mem_range_self T M⟩ = M h := by
    have : T.quotKerEquivRange.symm ⟨T M,LinearMap.mem_range_self T M⟩ =
        (LinearMap.ker T).mkQ M := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker T).liftQ ev hk (T.quotKerEquivRange.symm _) = _
    rw [this]
    rfl
  let ψ : StrongDual ℝ (LinearMap.range T) := φ.mkContinuous C (by
    rintro ⟨_,M,rfl⟩
    rw [hφ]
    exact hn M)
  obtain ⟨Ψ,hΨ,hN⟩ := exists_extension_norm_eq (LinearMap.range T) ψ
  let u := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm Ψ
  let K := (LinearMap.range T).topologicalClosure
  have : CompleteSpace K := (LinearMap.range T).isClosed_topologicalClosure.completeSpace_coe
  let w := K.starProjection u
  have hw : w ∈ K := K.starProjection_apply_mem u
  have hp (M) : inner ℝ w (T M) = M h := by
    have hm : T M ∈ K := (LinearMap.range T).le_topologicalClosure (LinearMap.mem_range_self T M)
    have h₁ : inner ℝ (u-w) (T M) = 0 := K.starProjection_inner_eq_zero u _ hm
    rw [inner_sub_left,sub_eq_zero] at h₁
    rw [← h₁,InnerProductSpace.toDual_symm_apply,← hφ M]
    exact hΨ ⟨T M,LinearMap.mem_range_self T M⟩
  have hu : ‖w‖ ≤ C := (K.norm_starProjection_apply_le u).trans
    (((LinearIsometryEquiv.norm_map _ _).trans hN).trans_le (φ.mkContinuous_norm_le hC _))
  let f := (Lp.memLp w).aestronglyMeasurable.mk w
  have hf : w =ᵐ[μ] f := (Lp.memLp w).aestronglyMeasurable.ae_eq_mk
  have hm : MemLp f 2 μ := (memLp_congr_ae hf).mp (Lp.memLp w)
  have hfw : hm.toLp f = w := by
    rw [← Lp.toLp_coeFn w (Lp.memLp w)]
    exact MemLp.toLp_congr _ _ hf.symm
  refine ⟨f,⟨(Lp.memLp w).aestronglyMeasurable.stronglyMeasurable_mk.measurable,hm,?_,fun M => ?_⟩,?_⟩
  · obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hw
    choose L hL using hx
    refine ⟨L,
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => ⇑(L n)) (fun n => memLp_dual_square (L n))
      f hm).mp ?_⟩
    rw [hfw]
    simp_rw [← hT,hL]
    exact ht
  · rw [← hp M,hT,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf,(memLp_dual_square (μ := μ) M).coeFn_toLp] with x h₁ h₂
    simp [h₁,h₂,mul_comm]
  · rw [shiftEnergy,hsq hm,hfw]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [IsGaussian μ] in
theorem density_restrict_le (s : Set E) (d : E → ℝ≥0∞) : (μ.restrict s).withDensity d ≤ μ.withDensity d :=
  Measure.le_iff.mpr fun A hA => by
    rw [withDensity_apply _ hA,withDensity_apply _ hA]
    exact lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self A) le_rfl

theorem ShiftScore.score_exp_eq (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (c*f x)) ∂μ = ENNReal.ofReal (exp (shiftEnergy μ f*c^2/2)) := by
  have hl : HasLaw f (gaussianReal 0 (shiftEnergy μ f).toNNReal) μ :=
    ⟨hs.measurable.aemeasurable,hs.score_law_eq hc⟩
  have hm : mgf f μ c = exp (shiftEnergy μ f*c^2/2) := by
    rw [mgf_gaussianReal hl,coe_toNNReal _ (shiftEnergy_nonneg _ _),zero_mul,zero_add]
  have hi : Integrable (fun x => exp (c*f x)) μ := mgf_pos_iff.mp (by rw [hm];exact exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  exact congrArg ENNReal.ofReal hm

/-- The exceptional mass in the comparison of a Gaussian measure with its shift. -/
def shiftTail (e b l : ℝ) := ENNReal.ofReal (exp (-(l*b)+l*(1+l)*e/2))

/-- A Gaussian measure and its shift bound each other up to a factor and a small additive error. -/
theorem ShiftScore.exists_compare (hc : (∫ x, x ∂μ) = 0) (hs : ShiftScore μ h f) (b : ℝ) {l : ℝ}
    (hl : 0 ≤ l) : ∃ A₁ A₂ : Set E, MeasurableSet A₁ ∧ MeasurableSet A₂ ∧
      μ.map (fun x => x+h) A₁ ≤ shiftTail (shiftEnergy μ f) b l ∧
      μ A₂ ≤ shiftTail (shiftEnergy μ f) b l ∧
      μ.map (fun x => x+h) ≤ ENNReal.ofReal (exp b) • μ+(μ.map fun x => x+h).restrict A₁ ∧
      μ ≤ ENNReal.ofReal (exp b) • μ.map (fun x => x+h)+μ.restrict A₂ := by
  let u := fun x => f x-shiftEnergy μ f/2
  have hu : Measurable u := hs.measurable.sub_const _
  have hA₁ : MeasurableSet {x | b < u x} := measurableSet_lt measurable_const hu
  have hA₂ : MeasurableSet {x | u x < -b} := measurableSet_lt hu measurable_const
  have he (c : ℝ) : ∫⁻ x, ENNReal.ofReal (exp (c*u x)) ∂μ =
      ENNReal.ofReal (exp (shiftEnergy μ f*c^2/2-c*(shiftEnergy μ f/2))) := by
    have h₁ (x : E) : ENNReal.ofReal (exp (c*u x)) =
        ENNReal.ofReal (exp (c*f x))*ENNReal.ofReal (exp (-(c*(shiftEnergy μ f/2)))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 2
      simp only [u]
      ring
    have hm : Measurable fun x => ENNReal.ofReal (exp (c*f x)) := by
      have := hs.measurable
      fun_prop
    simp_rw [h₁]
    rw [lintegral_mul_const _ hm,hs.score_exp_eq hc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    rfl
  have hsplit (ν : Measure E) {A : Set E} (hA : MeasurableSet A) {B : Measure E}
      (h' : ν.restrict Aᶜ ≤ B) : ν ≤ B+ν.restrict A :=
    (Measure.restrict_compl_add_restrict hA).symm.trans_le (add_le_add_left h' _)
  have hd : μ.map (fun x => x+h) = μ.withDensity fun x => ENNReal.ofReal (exp (u x)) :=
    hs.map_add_eq_withDensity_shiftDensity hc
  have hmu : Measurable fun x => ENNReal.ofReal (exp (u x)) := by fun_prop
  refine ⟨_,_,hA₁,hA₂,?_,?_,hsplit _ hA₁ ?_,hsplit _ hA₂ ?_⟩
  · rw [hd,withDensity_apply _ hA₁]
    calc ∫⁻ x in {x | b < u x}, ENNReal.ofReal (exp (u x)) ∂μ
        ≤ ∫⁻ x in {x | b < u x}, ENNReal.ofReal (exp (-(l*b)))*ENNReal.ofReal (exp ((1+l)*u x)) ∂μ := by
          refine setLIntegral_mono' hA₁ fun x hx => ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          nlinarith [mul_nonneg hl (sub_nonneg.mpr (le_of_lt (show b < u x from hx)))]
      _ ≤ ∫⁻ x, ENNReal.ofReal (exp (-(l*b)))*ENNReal.ofReal (exp ((1+l)*u x)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = shiftTail (shiftEnergy μ f) b l := by
          rw [lintegral_const_mul _ (by fun_prop),he,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
            shiftTail]
          congr 2
          ring
  · calc μ {x | u x < -b} = ∫⁻ x in {x | u x < -b}, 1 ∂μ := by rw [setLIntegral_one]
      _ ≤ ∫⁻ x in {x | u x < -b}, ENNReal.ofReal (exp (-(l*b)))*ENNReal.ofReal (exp (-l*u x)) ∂μ := by
          refine setLIntegral_mono' hA₂ fun x hx => ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← ENNReal.ofReal_one,← exp_zero]
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          nlinarith [mul_nonneg hl (sub_nonneg.mpr (le_of_lt (show u x < -b from hx)))]
      _ ≤ ∫⁻ x, ENNReal.ofReal (exp (-(l*b)))*ENNReal.ofReal (exp (-l*u x)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = shiftTail (shiftEnergy μ f) b l := by
          rw [lintegral_const_mul _ (by fun_prop),he,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
            shiftTail]
          congr 2
          ring
  · rw [hd,restrict_withDensity hA₁.compl,← withDensity_const]
    refine (withDensity_mono ((ae_restrict_iff' hA₁.compl).mpr (ae_of_all _ fun x hx => ?_))).trans
      (density_restrict_le _ _)
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (not_lt.mp hx))
  · rw [hd,← withDensity_smul _ hmu]
    refine le_trans ?_ (density_restrict_le {x | u x < -b}ᶜ _)
    conv_lhs => rw [← withDensity_one (μ := μ.restrict {x | u x < -b}ᶜ)]
    refine withDensity_mono ((ae_restrict_iff' hA₂.compl).mpr (ae_of_all _ fun x hx => ?_))
    have hx' : -b ≤ u x := not_lt.mp hx
    rw [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
      ← ENNReal.ofReal_one,← exp_zero]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

end NonparametricBayes

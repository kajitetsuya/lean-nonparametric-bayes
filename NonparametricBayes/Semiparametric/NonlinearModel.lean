/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NonlinearPosterior
public import NonparametricBayes.Semiparametric.InverseTheorem

/-! # The regression model with a random design
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, (3)–(8), journal pp. 3257–3259 (PDF pp. 3–5). An observation is a design point and a response with normal noise of a known level. Division by the noise level gives a model with unit noise. The posterior is any Markov kernel that satisfies the disintegration identity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

section Mass
variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι} {G : E → X → V} {T : E →ₗ[ℝ] X → V}
    {C : ℝ} {Λ : Measure X} [IsProbabilityMeasure Λ] {θ₀ h : E}
    {n : ι → ℕ} {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {δ b σ : ι → ℝ} {S : ι → Set E}
    {d D L K : ℝ} {F : (Σ i, Fin (n i) → X × V) → Measure E} [∀ q, IsProbabilityMeasure (F q)]

/-- The normal limit needs only a vanishing posterior mass off the retained set. The exponent `L` of the
evidence bound is then free, so no condition links it to the noise level. -/
theorem tendsto_normal_of_mass (hG : ForwardMap G T C) (hK : ∀ θ x, ‖G θ x-G θ₀ x‖ ≤ K)
    (hS : ∀ i, MeasurableSet (S i))
    (hr : LocalRates l G T Λ θ₀ h n S b σ) (hp : PriorRates l G T Λ θ₀ h n μ δ d D L)
    (hv : Tendsto (fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q (S q.1)ᶜ)
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0)) :
    Tendsto (fun q : Σ i, Fin (n i) → X × V =>
      law (noisePosterior G θ₀ μ F q) (hG.score_measurable (Λ := Λ) θ₀ h q.2))
        (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 (centered (information T Λ h))) := by
  choose e h₁ h₂ using hG.exists_eventually_matched_regressionWeight hS hr μ
  have hp₁ : Tendsto (fun q : Σ i, Fin (n i) → X × V => noisePosterior G θ₀ μ F q (S q.1))
      (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 1) := by
    have h₃ := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hv (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h₃
    refine h₃.congr fun q => ?_
    rw [← prob_compl_eq_one_sub (hS q.1).compl,compl_compl]
  exact tendsto_retained_shift (l := outerLimit l fun i => noiseLaw V Λ (n i)) (X := fun _ => E)
    (ρ := fun q : Σ i, Fin (n i) → X × V => μ q.1) (F := F)
    (w := fun q => regressionWeight G θ₀ q.2) (S := fun q => S q.1) (f := fun q => scoreGap T Λ θ₀ h q.2)
    (g := fun t q θ => regressionWeight G θ₀ q.2 (θ-(t/√(n q.1)) • h))
    (τ := fun t q θ => θ-(t/√(n q.1)) • h) (v := information T Λ h) (d := e)
    (fun q => measurable_regressionWeight hG.measurable θ₀ q.2)
    (fun q => hG.score_measurable θ₀ h q.2) (fun q => hS q.1)
    (fun t q => by fun_prop) (fun t q x => by
      rw [neg_div,neg_smul]
      abel) (eventually_lintegral_regressionWeight_mem_Ioo_zero hG.measurable θ₀ l) hp₁ h₁ h₂
    (shiftTransfer_outerLimit hG.measurable hK hp F)

end Mass

section Shift
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem shiftScore_stdGaussian (a : V) : ShiftScore (stdGaussian V) a (fun e => inner ℝ e a) where
  measurable := by fun_prop
  square := by
    have h : (fun e : V => inner ℝ e a) = innerSL ℝ a := funext fun e => real_inner_comm _ _
    rw [h]
    exact memLp_dual_square _
  limit := by
    refine ⟨fun _ => innerSL ℝ a,?_⟩
    have h : (fun e : V => inner ℝ e a) = innerSL ℝ a := funext fun e => real_inner_comm _ _
    rw [h]
    simp only [sub_self,eLpNorm_zero]
    exact tendsto_const_nhds
  pairing M := by
    have h₁ := covarianceBilin_apply (IsGaussian.memLp_id (stdGaussian V) 2 (by simp)) a
      ((InnerProductSpace.toDual ℝ V).symm M)
    rw [covarianceBilin_stdGaussian] at h₁
    have h₂ : (stdGaussian V)[id] = 0 := integral_id_stdGaussian
    simp only [h₂,sub_zero,InnerProductSpace.toDual_symm_apply] at h₁
    have h₃ : (innerSL ℝ a) ((InnerProductSpace.toDual ℝ V).symm M) = M a := by
      rw [innerSL_apply_apply,real_inner_comm,InnerProductSpace.toDual_symm_apply]
    rw [← h₃]
    refine h₁.trans (integral_congr_ae (ae_of_all _ fun e => ?_))
    simp only [real_inner_comm]

theorem shiftEnergy_eq_sq_norm (a : V) : shiftEnergy (stdGaussian V) (fun e => inner ℝ e a) =
    ‖a‖^2 := by
  have h := (shiftScore_stdGaussian a).pairing (innerSL ℝ a)
  rw [innerSL_apply_apply,real_inner_self_eq_norm_sq] at h
  rw [h,shiftEnergy]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  simp only [innerSL_apply_apply]
  rw [real_inner_comm e a]
  ring

theorem map_add_eq_withDensity_stdGaussian (a : V) : (stdGaussian V).map (fun e => e+a) =
    (stdGaussian V).withDensity fun e => ENNReal.ofReal (exp (inner ℝ e a-‖a‖^2/2)) := by
  rw [(shiftScore_stdGaussian a).map_add_eq_withDensity_shiftDensity integral_id_stdGaussian]
  unfold shiftDensity
  rw [shiftEnergy_eq_sq_norm]

end Shift

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- One design point and noise after a change of the regression function. -/
theorem map_fst_eq_withDensity_pairLaw {Λ : Measure X} [IsProbabilityMeasure Λ] {D : X → V}
    (hD : Measurable D) :
    (pairLaw V Λ).map (fun p => (p.1,p.2+D p.1)) =
      (pairLaw V Λ).withDensity fun p => ENNReal.ofReal (exp (inner ℝ p.2 (D p.1)-‖D p.1‖^2/2)) := by
  have hs : Measurable fun p : X × V => (p.1,p.2+D p.1) := by fun_prop
  have hd : Measurable fun p : X × V => ENNReal.ofReal (exp (inner ℝ p.2 (D p.1)-‖D p.1‖^2/2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hs,lintegral_withDensity_eq_lintegral_mul _ hd hf,pairLaw,
    lintegral_prod (fun p : X × V => f (p.1,p.2+D p.1)) (hf.comp hs).aemeasurable,
    lintegral_prod _ (hd.mul hf).aemeasurable]
  refine lintegral_congr fun x => ?_
  have h₁ : Measurable fun e : V => f (x,e) := hf.comp measurable_prodMk_left
  have h₂ := lintegral_map (μ := stdGaussian V) h₁ (show Measurable fun e : V => e+D x by fun_prop)
  rw [map_add_eq_withDensity_stdGaussian,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h₁]
      at h₂
  exact h₂.symm

variable {n : ℕ}

/-- The noise law after a change of the regression function. -/
theorem withDensity_noiseLaw_eq_map_fst {Λ : Measure X} [IsProbabilityMeasure Λ] {G : E → X → V}
    (hG : ∀ θ, Measurable (G θ)) (θ₀ θ : E) :
    (noiseLaw V Λ n).withDensity (fun ω => regressionWeight G θ₀ ω θ) =
      (noiseLaw V Λ n).map fun ω i => ((ω i).1,(ω i).2+(G θ (ω i).1-G θ₀ (ω i).1)) := by
  have hD : Measurable fun x => G θ x-G θ₀ x := (hG θ).sub (hG θ₀)
  have hs : Measurable fun p : X × V => (p.1,p.2+(G θ p.1-G θ₀ p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hD.comp measurable_fst))
  have := isProbabilityMeasure_map (pairLaw V Λ) hs.aemeasurable
  have h₁ := Measure.pi_map_pi (μ := fun _ : Fin n => pairLaw V Λ)
    (f := fun _ p => (p.1,p.2+(G θ p.1-G θ₀ p.1))) fun _ => hs.aemeasurable
  unfold noiseLaw
  rw [h₁,← pi_withDensity_eq_withDensity_prod (Q := fun _ : Fin n => pairLaw V Λ)
    (f := fun _ p => ENNReal.ofReal (exp (inner ℝ p.2 (G θ p.1-G θ₀ p.1)-‖G θ p.1-G θ₀ p.1‖^2/2)))
    (fun _ => by
      have h₂ : Measurable fun p : X × V => G θ p.1-G θ₀ p.1 := hD.comp measurable_fst
      fun_prop) fun _ => (map_fst_eq_withDensity_pairLaw hD).symm]
  congr 1
  funext ω
  rw [regressionWeight,logRatio,exp_sum,ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]

/-- Division of the regression function by the noise level. -/
def whiten (s : ℝ) (G : E → X → V) (θ : E) (x : X) : V := s⁻¹ • G θ x

/-- The observations at noise level `s`. -/
def regressionData (G : E → X → V) (s : ℝ) (θ : E) (ω : Fin n → X × V) (i : Fin n) : X × V :=
  ((ω i).1,G θ (ω i).1+s • (ω i).2)

variable [MeasurableSpace E] {G : E → X → V}

omit [FiniteDimensional ℝ V] in
theorem whiten_measurable (hG : Measurable (Function.uncurry G)) (s : ℝ) : Measurable (Function.uncurry (whiten s G)) := hG.const_smul s⁻¹

theorem regression_data_measurable (hG : Measurable (Function.uncurry G)) (s : ℝ) :
    Measurable (Function.uncurry (regressionData (n := n) G s)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h₁ : Measurable fun p : E × (Fin n → X × V) => p.2 i := (measurable_pi_apply i).comp measurable_snd
  exact h₁.fst.prodMk ((hG.comp (measurable_fst.prodMk h₁.fst)).add (h₁.snd.const_smul s))

/-- The observations as an invertible function of the design and the noise. -/
def dataEquiv (hG : Measurable (Function.uncurry G)) {s : ℝ} (hs : s ≠ 0) (θ : E) :
    (Fin n → X × V) ≃ᵐ (Fin n → X × V) where
  toFun := regressionData G s θ
  invFun y i := ((y i).1,s⁻¹ • ((y i).2-G θ (y i).1))
  left_inv ω := by
    funext i
    simp [regressionData,smul_smul,hs]
  right_inv y := by
    funext i
    simp [regressionData,smul_smul,hs]
  measurable_toFun := (regression_data_measurable hG s).comp measurable_prodMk_left
  measurable_invFun := by
    change Measurable fun (y : Fin n → X × V) i => ((y i).1,s⁻¹ • ((y i).2-G θ (y i).1))
    refine measurable_pi_iff.mpr fun i => ?_
    have h₁ : Measurable fun y : Fin n → X × V => y i := measurable_pi_apply i
    have h₂ : Measurable (G θ) := hG.comp measurable_prodMk_left
    exact h₁.fst.prodMk ((h₁.snd.sub (h₂.comp h₁.fst)).const_smul s⁻¹)

/-- The law of the observations given the parameter. -/
def regressionModel (hG : Measurable (Function.uncurry G)) (Λ : Measure X) [IsProbabilityMeasure Λ] (s : ℝ)
    (n : ℕ) : Kernel E (Fin n → X × V) where
  toFun θ := (noiseLaw V Λ n).map (regressionData G s θ)
  measurable' := by
    have h (θ : E) : (noiseLaw V Λ n).map (regressionData G s θ) =
        ((noiseLaw V Λ n).map (Prod.mk θ)).map (Function.uncurry (regressionData G s)) := by
      rw [Measure.map_map (regression_data_measurable hG s) measurable_prodMk_left]
      rfl
    simp_rw [h]
    exact (Measure.measurable_map _ (regression_data_measurable hG s)).comp Measurable.map_prodMk_left

variable {Λ : Measure X} [IsProbabilityMeasure Λ] {s : ℝ}

theorem regressionModel_eq_map_regressionData (hG : Measurable (Function.uncurry G)) (θ : E) :
    regressionModel hG Λ s n θ = (noiseLaw V Λ n).map (regressionData G s θ) := rfl

theorem isMarkovKernel_regressionModel (hG : Measurable (Function.uncurry G)) :
    IsMarkovKernel (regressionModel hG Λ s n) :=
  ⟨fun _ => isProbabilityMeasure_map _
      (regression_data_measurable hG s).of_uncurry_left.aemeasurable⟩
attribute [instance] isMarkovKernel_regressionModel

/-- The likelihood ratio of the observations is the regression weight after division by the noise level. -/
theorem regressionModel_eq_withDensity_regressionModel (hG : Measurable (Function.uncurry G))
    (hs : s ≠ 0) (θ₀ θ : E) :
    regressionModel hG Λ s n θ = (regressionModel hG Λ s n θ₀).withDensity fun y =>
      regressionWeight (whiten s G) θ₀ ((dataEquiv hG hs θ₀).symm y) θ := by
  have hg : Measurable (Function.uncurry (whiten s G)) := whiten_measurable hG s
  have h₁ :=
      mapped_density_eq (noiseLaw V Λ n) (dataEquiv (n := n) hG hs θ₀) fun ω => regressionWeight
        (whiten s G) θ₀ ω θ
  refine Eq.trans ?_ h₁
  have hm : Measurable fun (ω : Fin n → X × V) i =>
      ((ω i).1,(ω i).2+(whiten s G θ (ω i).1-whiten s G θ₀ (ω i).1)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have h₂ : Measurable fun ω : Fin n → X × V => ω i := measurable_pi_apply i
    have h₃ (θ : E) : Measurable (whiten s G θ) := hg.comp measurable_prodMk_left
    exact h₂.fst.prodMk (h₂.snd.add (((h₃ θ).comp h₂.fst).sub ((h₃ θ₀).comp h₂.fst)))
  rw [withDensity_noiseLaw_eq_map_fst (G := whiten s G) (fun θ => hg.comp measurable_prodMk_left) θ₀
      θ,
    Measure.map_map (dataEquiv hG hs θ₀).measurable hm,regressionModel_eq_map_regressionData]
  congr 1
  funext ω i
  change ((ω i).1,G θ (ω i).1+s • (ω i).2) =
    ((ω i).1,G θ₀ (ω i).1+s • ((ω i).2+(s⁻¹ • G θ (ω i).1-s⁻¹ • G θ₀ (ω i).1)))
  rw [smul_add,smul_sub,smul_inv_smul₀ hs,smul_inv_smul₀ hs]
  congr 1
  abel

attribute [local irreducible] regressionWeight

/-- Every version of the posterior is the likelihood update for almost every design and noise. -/
theorem ae_regressionData_eq_weightedUpdate
    [MeasurableSpace.CountableOrCountablyGenerated (Fin n → X × V) E]
    (hG : Measurable (Function.uncurry G)) (hs : s ≠ 0) (θ₀ : E)
    {μ : Measure E} [IsProbabilityMeasure μ] {R : Kernel (Fin n → X × V) E} [IsMarkovKernel R]
    (hR : IsPosterior μ (regressionModel hG Λ s n) R) : ∀ᵐ ω ∂noiseLaw V Λ n, ∀ F : Measure E,
      R (regressionData G s θ₀ ω) = weightedUpdate μ (regressionWeight (whiten s G) θ₀ ω) F := by
  let S := dataEquiv (n := n) hG hs θ₀
  let w := fun y => regressionWeight (whiten s G) θ₀ (S.symm y)
  have hg : Measurable (Function.uncurry (whiten s G)) := whiten_measurable hG s
  have hw : Measurable (Function.uncurry w) :=
    (weight_measurable hg θ₀).comp ((S.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hd : ∀ᵐ θ ∂μ, regressionModel hG Λ s n θ = (regressionModel hG Λ s n θ₀).withDensity fun y => w y θ :=
    ae_of_all _ (regressionModel_eq_withDensity_regressionModel hG hs θ₀)
  let F₀ : Kernel (Fin n → X × V) E := Kernel.const _ μ
  have hz : Measurable fun y => ∫⁻ θ, w y θ ∂μ := hw.lintegral_prod_right
  have h₀ := ae_lintegral_regressionWeight_mem_Ioo_zero (V := V) (Λ := Λ) (n := n) hg θ₀ μ
  have h₂ : regressionModel hG Λ s n θ₀ ≪ regressionModel hG Λ s n ∘ₘ μ := by
    rw [predictive_eq_withDensity hw hd]
    refine withDensity_absolutelyContinuous' hz.aemeasurable ?_
    refine (ae_map_iff S.measurable.aemeasurable (hz (measurableSet_singleton 0).compl)).mpr ?_
    filter_upwards [h₀] with ω hω
    have h₃ : w (S ω) = regressionWeight (whiten s G) θ₀ ω := by simp only [w,S.symm_apply_apply]
    change ∫⁻ θ, w (S ω) θ ∂μ ≠ 0
    rw [h₃]
    exact hω.1.ne'
  have h₁ := hR.ae_eq (isPosterior_updateKernel hw hd F₀) h₂
  have h₃ := ae_of_ae_map S.measurable.aemeasurable h₁
  filter_upwards [h₃,h₀] with ω hω₁ hω₂ F
  have h₄ : R (regressionData G s θ₀ ω) = weightedUpdate μ (w (S ω)) (F₀ (S ω)) := hω₁
  have h₅ : w (S ω) = regressionWeight (whiten s G) θ₀ ω := by simp only [w,S.symm_apply_apply]
  rw [h₄,h₅,weightedUpdate,weightedUpdate,ite_eq_left hω₂,ite_eq_left hω₂]

section Exists
variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] {G : E → X → V}
    {Λ : Measure X} [IsProbabilityMeasure Λ] {s : ℝ} {n : ℕ}

/-- A version of the posterior exists for every prior. -/
theorem posterior_exists (hG : Measurable (Function.uncurry G)) (hs : s ≠ 0) (μ : Measure E)
    [IsProbabilityMeasure μ] : ∃ R : Kernel (Fin n → X × V) E, ∃ _ : IsMarkovKernel R,
      IsPosterior μ (regressionModel hG Λ s n) R := by
  obtain ⟨θ₀⟩ := μ.nonempty_of_neZero
  let S := dataEquiv (n := n) hG hs θ₀
  let w := fun y => regressionWeight (whiten s G) θ₀ (S.symm y)
  have hw : Measurable (Function.uncurry w) := (weight_measurable (whiten_measurable hG s) θ₀).comp
    ((S.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hd : ∀ᵐ θ ∂μ, regressionModel hG Λ s n θ = (regressionModel hG Λ s n θ₀).withDensity fun y => w y θ :=
    ae_of_all _ (regressionModel_eq_withDensity_regressionModel hG hs θ₀)
  let F₀ : Kernel (Fin n → X × V) E := Kernel.const _ μ
  exact ⟨updateKernel μ w hw F₀,inferInstance,isPosterior_updateKernel hw hd F₀⟩
end Exists


end NonparametricBayes.NonlinearInverseProblem

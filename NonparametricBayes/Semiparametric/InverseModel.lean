/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.InverseIntervals
public import NonparametricBayes.Posterior.Bayes

/-! # The observation model of a linear inverse problem
Giordano and Kekkonen, arXiv:1811.04058v4, (2.1)–(2.4), PDF p. 4. The data are the coordinates of the image of the parameter plus independent normal noise. The posterior is any Markov kernel that satisfies the disintegration identity, so the results hold for every version of it.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open WhiteNoise FractionalPosterior CredibleInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] Coord) (θ : E) (ε : ℝ)

/-- The observation at the parameter `x` with standard noise `z`. -/
def observe (x : E) (z : ℕ → ℝ) (i : ℕ) : ℝ := A x i+ε*z i

variable {ε}

/-- The observation as an invertible function of the noise. -/
def observeEquiv (hε : ε ≠ 0) : (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) where
  toFun := observe A ε θ
  invFun y i := ε⁻¹*(y i-A θ i)
  left_inv z := by
    funext i
    simp only [observe,add_sub_cancel_left]
    field_simp
  right_inv y := by
    funext i
    simp only [observe]
    field_simp
    ring
  measurable_toFun := by
    change Measurable (observe A ε θ)
    unfold observe
    fun_prop
  measurable_invFun := by
    change Measurable fun (y : ℕ → ℝ) i => ε⁻¹*(y i-A θ i)
    fun_prop

variable (ε) [MeasurableSpace E] [BorelSpace E]

theorem observe_measurable : Measurable (Function.uncurry (observe A ε)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Continuous fun x => A x i := ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous).comp A.continuous
  have h₁ : Measurable fun q : E × (ℕ → ℝ) => ε*q.2 i := by fun_prop
  exact (h.measurable.comp measurable_fst).add h₁

/-- The model of the data given the parameter. -/
def response : Kernel E (ℕ → ℝ) where
  toFun x := noise.map (observe A ε x)
  measurable' := by
    have h (x : E) : noise.map (observe A ε x) =
        (noise.map (Prod.mk x)).map (Function.uncurry (observe A ε)) := by
      rw [Measure.map_map (observe_measurable A ε) measurable_prodMk_left]
      rfl
    simp_rw [h]
    exact (Measure.measurable_map _ (observe_measurable A ε)).comp Measurable.map_prodMk_left

theorem response_apply (x : E) : response A ε x = noise.map (observe A ε x) := rfl

theorem isMarkovKernel_response : IsMarkovKernel (response A ε) :=
  ⟨fun _ => isProbabilityMeasure_map noise (observe_measurable A ε).of_uncurry_left.aemeasurable⟩
attribute [instance] isMarkovKernel_response

variable {ε}

theorem mapped_density_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X)
    (T : X ≃ᵐ Y)
    (g : X → ℝ≥0∞) : (P.withDensity g).map T = (P.map T).withDensity fun y => g (T.symm y) := by
  ext s hs
  rw [T.map_apply,withDensity_apply _ hs,withDensity_apply _ (T.measurable hs),T.restrict_map,
    lintegral_map_equiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem observe_shift_eq (hε : ε ≠ 0) (x : E) (z : ℕ → ℝ) :
    observe A ε θ (z+shiftAt A θ ε x) = observe A ε x z := by
  funext i
  simp only [observe,shiftAt,map_sub,FunLike.coe_smul,FunLike.coe_sub,Pi.add_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

/-- The likelihood ratio of the data relative to the truth. -/
theorem response_eq_withDensity_response (hε : ε ≠ 0) (x : E) : response A ε x =
    (response A ε θ).withDensity fun y => noiseWeight A θ ε ((observeEquiv A θ hε).symm y) x := by
  have h₁ := mapped_density_eq noise (observeEquiv A θ hε) fun z => noiseWeight A θ ε z x
  refine Eq.trans ?_ h₁
  have h₂ := withDensity_noise_eq_sequenceLaw (hasSum_sq (shiftAt A θ ε x)).summable
  change _ = Measure.map _ (noise.withDensity fun z => ENNReal.ofReal
    (exp (noiseScore (shiftAt A θ ε x) z)))
  rw [h₂,← map_add_eq_sequenceLaw,Measure.map_map (observeEquiv A θ hε).measurable (show Measurable
    fun z : ℕ → ℝ => z+⇑(shiftAt A θ ε x) from measurable_id.add_const _),response_apply]
  exact congrArg (fun g => noise.map g) (funext fun z => (observe_shift_eq A θ hε x z).symm)

attribute [local irreducible] noiseWeight

variable [SecondCountableTopology E] {A θ} {μ : Measure E} [IsProbabilityMeasure μ]

/-- Every version of the posterior is the likelihood update for almost every noise at the truth. -/
theorem ae_observe_eq_weightedUpdate (hε : ε ≠ 0) {R : Kernel (ℕ → ℝ) E} [IsMarkovKernel R]
    (hR : IsPosterior μ (response A ε) R) : ∀ᵐ z ∂noise, ∀ F : Measure E,
      R (observe A ε θ z) = weightedUpdate μ (noiseWeight A θ ε z) F := by
  let T := observeEquiv A θ hε
  let w := fun y => noiseWeight A θ ε (T.symm y)
  have hw : Measurable (Function.uncurry w) :=
    (noise_weight_measurable A θ ε).comp ((T.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hd : ∀ᵐ x ∂μ, response A ε x = (response A ε θ).withDensity fun y => w y x :=
    ae_of_all _ (response_eq_withDensity_response A θ hε)
  let G : Kernel (ℕ → ℝ) E := Kernel.const _ μ
  have hz : Measurable fun y => ∫⁻ x, w y x ∂μ := hw.lintegral_prod_right
  have h₂ : response A ε θ ≪ response A ε ∘ₘ μ := by
    rw [predictive_eq_withDensity hw hd]
    refine withDensity_absolutelyContinuous' hz.aemeasurable (ae_of_all _ fun y => ?_)
    refine ((lintegral_pos_iff_support (measurable_noiseWeight A θ ε (T.symm y))).mpr ?_).ne'
    have h₃ : Function.support (noiseWeight A θ ε (T.symm y)) = univ :=
      eq_univ_of_forall fun x => (noise_weight_pos A θ ε _ x).ne'
    rw [h₃,measure_univ]
    exact zero_lt_one
  have h₁ := hR.ae_eq (isPosterior_updateKernel hw hd G) h₂
  have h₃ := ae_of_ae_map T.measurable.aemeasurable h₁
  filter_upwards [h₃,ae_lintegral_noiseWeight_mem_Ioo_zero (A := A) (θ := θ) (μ := μ) ε] with z hz₁
      hz₂ F
  have h₄ : R (observe A ε θ z) = weightedUpdate μ (w (T z)) (G (T z)) := hz₁
  have h₅ : w (T z) = noiseWeight A θ ε z := by simp only [w,T.symm_apply_apply]
  rw [h₄,h₅,weightedUpdate,weightedUpdate,ite_eq_left hz₂,ite_eq_left hz₂]

/-- Limits in outer probability can be computed after an invertible change of the observations. -/
theorem tendsto_outer_transfer {I β : Type*} {X Y : I → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] {l : Filter I} {P : ∀ i, Measure (X i)} {T : ∀ i, X i → Y i}
    (hT : ∀ᶠ i in l, MeasurableEmbedding (T i)) {g : (Σ i, Y i) → β} {L : Filter β}
    (h : Tendsto (fun q : Σ i, X i => g ⟨q.1,T q.1 q.2⟩) (outerLimit l P) L) :
    Tendsto g (outerLimit l fun i => (P i).map (T i)) L := by
  intro s hs
  have h₁ : Tendsto (fun i => P i {x | g ⟨i,T i x⟩ ∉ s}) l (𝓝 0) := h hs
  refine h₁.congr' (hT.mono fun i hi => ?_)
  exact (hi.map_apply (P i) {y | g ⟨i,y⟩ ∉ s}).symm

end NonparametricBayes.InverseProblem

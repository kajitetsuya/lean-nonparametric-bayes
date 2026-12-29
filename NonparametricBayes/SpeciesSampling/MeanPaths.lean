/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.DistinctMeasurable
import NonparametricBayes.SpeciesSampling.MeanOscillation
import NonparametricBayes.SpeciesSampling.RandomLimit
import NonparametricBayes.SpeciesSampling.UniformPaths

/-! # Data sequences for the Pitman–Yor posterior with an integrable envelope
Used for Franssen and van der Vaart (2022), Theorem 1. For a Donsker class with an integrable envelope, the bounds on the data that are used for the oscillation of the posterior hold with probability close to one for large samples. Outer probabilities are used. The laws of finitely many values of the posterior process are measurable functions of the data, and they converge for almost every data sequence.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.MeanPosterior
open PosteriorArray SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination EmpiricalProcess.CubeRoot
open BridgeLimit (atMeasure measurable_atMeasure)

attribute [local instance] isProbabilityMeasure_innovation

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S} [IsProbabilityMeasure P₀]

omit hG in
/-- The bound for averages holds when a measurable random variable is small. -/
theorem exists_average_dominated (hd : IsDonskerL2 P₀ (range f)) (hm : ∀ t, Measurable (f t))
    (hi : Integrable F P₀) (hb : ∀ t x, abs (f t x) ≤ F x) :
    ∃ D : ℕ → (ℕ → S) → ℝ≥0∞, (∀ n, Measurable (D n)) ∧ (∀ᵐ ω ∂canonLaw P₀, Tendsto (fun n => D n ω) atTop (𝓝 0)) ∧ ∀ n ω, ∀ ε : ℝ, 0 < ε → D n ω ≤ ENNReal.ofReal ε → AverageBound P₀ f ω n ε := by
  let H : Set (S → ℝ) := range fun p : T × T => f p.1-f p.2
  have h₁ :=
      isGlivenkoCantelli_gc_class hd (by rintro _ ⟨t,rfl⟩; exact hm t) hi
        (by rintro _ ⟨t,rfl⟩; exact hb t)
  have hH : IsGlivenkoCantelli P₀ H := by
    obtain ⟨h₂,D,hD,hD₁,hD₂⟩ := h₁
    refine ⟨?_,fun n ω => D n ω+D n ω,fun n => (hD n).add (hD n),fun n ω => iSup₂_le ?_,hD₂.mono fun ω h => by simpa using h.add h⟩
    · rintro _ ⟨p,rfl⟩
      exact (h₂ _ ⟨p.1,rfl⟩).sub (h₂ _ ⟨p.2,rfl⟩)
    · rintro _ ⟨p,rfl⟩
      have h₃ (t : T) : ENNReal.ofReal |empDev P₀ canonSample n (f t) ω| ≤ D n ω := le_trans (le_iSup₂ (f := fun (g : S → ℝ) (_ : g ∈ range f) => ENNReal.ofReal |empDev P₀ canonSample n g ω|) (f t) ⟨t,rfl⟩) (hD₁ n ω)
      have h₄ : empDev P₀ canonSample n (f p.1-f p.2) ω = empDev P₀ canonSample n (f p.1) ω-empDev P₀ canonSample n (f p.2) ω := by
        unfold empDev
        simp only [Pi.sub_apply]
        rw [integral_sub (h₂ _ ⟨p.1,rfl⟩) (h₂ _ ⟨p.2,rfl⟩),Finset.sum_sub_distrib]
        ring
      beta_reduce
      rw [h₄]
      refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (h₃ _) (h₃ _)
  have h₂ := NonparametricBayes.Contraction.contraction_gc (G := fun x => 2*F x) (hi.const_mul 2) (by
    rintro _ ⟨p,rfl⟩ x
    refine (abs_sub (f p.1 x) (f p.2 x)).trans ?_
    linarith [hb p.1 x,hb p.2 x]) (by rintro _ ⟨p,rfl⟩; exact (hm _).sub (hm _)) hH (φ := abs) (fun x y => abs_abs_sub_abs_le_abs_sub x y) abs_zero
  obtain ⟨-,D,hD,hD₁,hD₂⟩ := h₂
  refine ⟨D,hD,hD₂,fun n ω ε hε hn t u => ?_⟩
  have h₃ : ENNReal.ofReal |empDev P₀ canonSample n (abs ∘ (f t-f u)) ω| ≤ ENNReal.ofReal ε :=
    le_trans (le_iSup₂ (f := fun (g : S → ℝ) (_ : g ∈ NonparametricBayes.Contraction.image abs H) => ENNReal.ofReal |empDev P₀ canonSample n g ω|) (abs ∘ (f t-f u)) ⟨_,⟨(t,u),rfl⟩,rfl⟩) ((hD₁ n ω).trans hn)
  have h₄ := (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hε.le).mp h₃)
  unfold empDev at h₄
  rw [div_eq_inv_mul]
  change (n : ℝ)⁻¹*∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i))-∫ x, abs (f t x-f u x) ∂P₀ ≤ ε at h₄
  linarith

omit hG in
/-- The bound for averages holds with probability tending to one. -/
theorem eventually_average_le (hd : IsDonskerL2 P₀ (range f)) (hm : ∀ t, Measurable (f t))
    (hi : Integrable F P₀) (hb : ∀ t x, abs (f t x) ≤ F x) {e κ : ℝ} (he : 0 < e) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, canonLaw P₀ {ω | ¬AverageBound P₀ f ω n e} ≤ ENNReal.ofReal κ := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_average_dominated hd hm hi hb
  filter_upwards
      [(DataPaths.tendsto_exceed hD h₁ (ENNReal.ofReal_pos.mpr he)).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.mpr hκ))] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  exact not_le.mp fun h => hω (h₂ n ω e he h)

omit hG in
/-- The bound for weighted sums holds with large probability. -/
theorem exists_weight (hd : IsDonskerL2 P₀ (range f)) (hFm : Measurable F) (hi : Integrable F P₀)
    (hb : ∀ t x, abs (f t x) ≤ F x) {e κ : ℝ} (he : 0 < e) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, canonLaw P₀ {ω | ¬WeightBound P₀ f ω δ n e} ≤ ENNReal.ofReal κ := by
  obtain ⟨δ,hδ,h⟩ :=
      exists_eventually_measure_canonLaw_le (R := innovation) hd hFm.aemeasurable hi
        (by rintro _ ⟨t,rfl⟩; exact hb t) lorentzNorm_innovation_ne_top he hκ
  refine ⟨δ,hδ,h.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
  refine (not_le.mp hω).trans_le ?_
  rw [(measurePreserving_sub_one n).lintegral_comp (measurable_supSum _)]
  refine lintegral_mono fun w => iSup_le fun p => ?_
  have hl' (t : T) : Integrable (f t) P₀ := (hd.1 _ ⟨t,rfl⟩).integrable one_le_two
  refine le_iSup₂_of_le (f := fun (h : S → ℝ) (_ : h ∈ centeredPairs P₀ (range f) δ) => ‖∑ i, w i*h (ω i)‖ₑ) (fun x => (f p.1.1-f p.1.2) x-∫ y, (f p.1.1-f p.1.2) y ∂P₀)
    ⟨_,⟨_,⟨p.1.1,rfl⟩,_,⟨p.1.2,rfl⟩,?_,rfl⟩,rfl⟩ (le_of_eq ?_)
  · rw [← ENNReal.ofReal_toReal ((hd.1 _ ⟨p.1.1,rfl⟩).sub (hd.1 _ ⟨p.1.2,rfl⟩)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr p.2
  · have h₅ : ∫ y, (f p.1.1-f p.1.2) y ∂P₀ = ∫ x, f p.1.1 x ∂P₀-∫ x, f p.1.2 x ∂P₀ := integral_sub (hl' _) (hl' _)
    rw [h₅]
    rfl

omit hG in
/-- The averages of the envelope converge. -/
theorem ae_tendsto_envelope (hFm : Measurable F) (hi : Integrable F P₀) : ∀ᵐ ω ∂canonLaw P₀,
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, F (ω i))/n) atTop (𝓝 (∫ x, F x ∂P₀)) := by
  have hm (i : ℕ) : MeasurePreserving (fun ω : ℕ → S => ω i) (canonLaw P₀) P₀ := measurePreserving_eval_infinitePi _ i
  have h := strong_law_ae_real (μ := canonLaw P₀) (fun i ω => F (ω i)) ((hm 0).integrable_comp_of_integrable hi)
    (fun i j hij => ((iIndepFun_canonSample P₀).comp (fun _ => F) fun _ => hFm).indepFun hij)
    (fun i => ⟨(hFm.comp (hm i).measurable).aemeasurable,(hFm.comp (hm 0).measurable).aemeasurable,by
      change Measure.map (F ∘ fun ω : ℕ → S => ω i) _ = Measure.map (F ∘ fun ω : ℕ → S => ω 0) _
      rw [← Measure.map_map hFm (hm i).measurable,← Measure.map_map hFm (hm 0).measurable,(hm i).map_eq,(hm 0).map_eq]⟩)
  have h₁ : ∫ ω, F (ω 0) ∂canonLaw P₀ = ∫ x, F x ∂P₀ := by
    have h₂ := integral_map (μ := canonLaw P₀) (hm 0).measurable.aemeasurable (f := F) hFm.aestronglyMeasurable
    rw [← h₂,(hm 0).map_eq]
  rwa [h₁] at h

omit hG in
/-- The averages of the envelope are bounded with probability tending to one. -/
theorem eventually_envelope_le (hFm : Measurable F) (hi : Integrable F P₀) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, canonLaw P₀ {ω | ¬(∑ i ∈ Finset.range n, F (ω i))/n ≤ ∫ x, F x ∂P₀+1} ≤ ENNReal.ofReal κ := by
  have hm (n : ℕ) : Measurable fun ω : ℕ → S => ENNReal.ofReal ((∑ i ∈ Finset.range n, F (ω i))/n-∫ x, F x ∂P₀) :=
    ENNReal.measurable_ofReal.comp (((Finset.measurable_fun_sum _ fun i _ => hFm.comp (measurable_pi_apply i)).div_const _).sub_const _)
  have h₁ : ∀ᵐ ω ∂canonLaw P₀, Tendsto (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ Finset.range n, F (ω i))/n-∫ x, F x ∂P₀)) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_envelope hFm hi] with ω hω
    have h₂ := ENNReal.tendsto_ofReal (hω.sub_const (∫ x, F x ∂P₀))
    rwa [sub_self,ENNReal.ofReal_zero] at h₂
  filter_upwards
      [(DataPaths.tendsto_exceed hm h₁ one_pos).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.mpr hκ))] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  refine ENNReal.one_lt_ofReal.mpr ?_
  linarith [not_le.mp hω]

section Values
variable [MeasurableEq S]

/-- The center of the paper is a measurable function of the data. -/
theorem measurable_sampleCenter (s : StickParameters) (G : Measure S) {g : S → ℝ} (hg : Measurable g) (n : ℕ) : Measurable fun ω : ℕ → S => sampleCenter s G g ω n := by
  have h₁ (ω : ℕ → S) : (distinctCount (prefixSample n ω) : ℝ) = distinctSum (fun _ => 1) ω n := by
    rw [← sum_distinct]
    simp
  have h₂ : Measurable fun ω : ℕ → S => (distinctCount (prefixSample n ω) : ℝ) := by
    rw [funext h₁]
    exact DistinctMeasurable.measurable_distinctSum measurable_const n
  have h₃ : Measurable fun ω : ℕ → S => (∑ i ∈ Finset.range n, g (ω i))/n := (Finset.measurable_fun_sum _ fun i _ => hg.comp (measurable_pi_apply i)).div_const _
  exact h₃.add (((h₂.div_const _).const_mul _).mul (measurable_const.sub ((DistinctMeasurable.measurable_distinctSum hg n).div h₂)))

/-- Finitely many values of the process, as a function of the data and the random measure. -/
def values (s : StickParameters) (G : Measure S) (f : T → S → ℝ) {k : ℕ} (c : Fin k → T) (n : ℕ) (z : (ℕ → S) × ProbabilityMeasure S) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => √(n : ℝ)*(atMeasure (f (c j)) z.2-sampleCenter s G (f (c j)) z.1 n)

theorem measurable_values (s : StickParameters) (G : Measure S) (hm : ∀ t, Measurable (f t)) {k : ℕ} (c : Fin k → T) (n : ℕ) : Measurable (values s G f c n) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => (((measurable_atMeasure (hm (c j))).comp measurable_snd).sub ((measurable_sampleCenter s G (hm (c j)) n).comp measurable_fst)).const_mul _)

/-- The laws of finitely many values are measurable functions of the data. -/
theorem measurable_law (s : StickParameters) (hm : ∀ t, Measurable (f t)) {k : ℕ} (c : Fin k → T) (n : ℕ) :
    Measurable fun ω : ℕ → S => (speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => values s G f c n (ω,P) := by
  let κ : Kernel (ℕ → S) (ProbabilityMeasure S) := (speciesPosterior (pitmanYorWeights s) G n).comap (prefixSample n) (measurable_prefixSample S n)
  have h := ((Kernel.id ×ₖ κ).map (values s G f c n)).measurable
  have h₁ : (fun ω : ℕ → S => (speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => values s G f c n (ω,P)) = (Kernel.id ×ₖ κ).map (values s G f c n) := by
    funext ω
    rw [Kernel.map_apply _ (measurable_values s G hm c n),Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map (measurable_values s G hm c n) measurable_prodMk_left]
    rfl
  rw [h₁]
  exact h

omit [IsProbabilityMeasure P₀] in
/-- The values of the process for almost every random measure under the posterior. -/
theorem ae_bridgeProcess_eq_sqrt (hf : MeanEnvelope F f G) (n : ℕ) (ω : ℕ → S) :
    ∀ᵐ P ∂speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω), ∀ t, bridgeProcess s G f ω n P t = √(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ae_of_all _ fun P t => ?_
    refine toLInf_apply (f := fun t => √((0 : ℕ) : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω 0)) ⟨0,?_⟩ t
    rintro _ ⟨t,rfl⟩
    simp
  · filter_upwards [ae_integrable_posterior_regular (s := s) (ω := ω) hf hn] with P hP t
    exact bridgeProcess_eq_sqrt hf hn hP t

omit [IsProbabilityMeasure P₀] in
theorem bridge_aemeasurable (hf : MeanEnvelope F f G) (n : ℕ) (ω : ℕ → S) (t : T) : AEMeasurable (fun P => bridgeProcess s G f ω n P t) (speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) :=
  ⟨fun P => √(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n),
      ((measurable_atMeasure (hf.measurable t)).sub_const _).const_mul
        _,(ae_bridgeProcess_eq_sqrt hf n ω).mono fun _ hP => hP t⟩

omit [IsProbabilityMeasure P₀] in
theorem map_coordVec_bridgeProcess_eq_map_values (hf : MeanEnvelope F f G) {k : ℕ} (c : Fin k → T)
    (n : ℕ) (ω : ℕ → S) :
    (speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map (fun P => coordVec c (bridgeProcess s G f ω n P)) = (speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => values s G f c n (ω,P) := by
  refine Measure.map_congr ((ae_bridgeProcess_eq_sqrt hf n ω).mono fun P hP => ?_)
  unfold coordVec values
  exact congrArg (WithLp.toLp 2) (funext fun j => hP (c j))

end Values

/-- The limit law of finitely many values. -/
def limitLaw (s : StickParameters) (G P₀ : Measure S) (f : T → S → ℝ) {k : ℕ} (c : Fin k → T) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian 0 (Matrix.of fun j l => limitCovariance s G P₀ ((diffusePart P₀).real univ) (f (c j)) (f (c l)))

instance (s : StickParameters) (G P₀ : Measure S) (f : T → S → ℝ) {k : ℕ} (c : Fin k → T) : IsProbabilityMeasure (limitLaw s G P₀ f c) := by
  unfold limitLaw
  infer_instance

/-- The distance between the law of finitely many values and the limit law. -/
def marginGap (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] [MeasurableEq S] (P₀ : Measure S) (f : T → S → ℝ) {k : ℕ} (c : Fin k → T) (n : ℕ) (ω : ℕ → S) : ℝ :=
  dBL ((speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => coordVec c (bridgeProcess s G f ω n P)) (limitLaw s G P₀ f c)

/-- Convergence of the integrals of bounded continuous functions gives convergence in the bounded Lipschitz distance. -/
theorem tendsto_dBL {k : ℕ} {μ : ℕ → Measure (EuclideanSpace ℝ (Fin k))}
    [hμ : ∀ n, IsProbabilityMeasure (μ n)] {ν : Measure (EuclideanSpace ℝ (Fin k))}
      [hν : IsProbabilityMeasure ν]
    (h : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin k)) ℝ, Tendsto (fun n => ∫ v, g v ∂μ n) atTop (𝓝 (∫ v, g v ∂ν))) : Tendsto (fun n => dBL (μ n) ν) atTop (𝓝 0) := by
  have h₁ : WeakConv μ (fun _ => id) atTop ν := fun g => (h g).congr fun n =>
    (outerExp_eq_integral (isBoundedMap_comp g _) g.continuous.measurable).symm
  have h₂ := h₁.tendsto_supBL1 (S := univ) (TopologicalSpace.IsSeparable.of_separableSpace _) (by rw [compl_univ,measure_empty])
  exact h₂.congr fun n => supBL1_id_eq_dBL μ ν n

/-- The laws of finitely many values converge for almost every data sequence. Only the functions are square integrable. -/
theorem ae_tendsto_marginGap [StandardBorelSpace S] (s : StickParameters) (hf : MeanEnvelope F f G)
    (hl : ∀ t, MemLp (f t) 2 P₀) {k : ℕ} (c : Fin k → T) : ∀ᵐ ω ∂canonLaw P₀,
      Tendsto (fun n => marginGap s G P₀ f c n ω) atTop (𝓝 0) := by
  have hp (n : ℕ) (ω : ℕ → S) : IsProbabilityMeasure ((speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => values s G f c n (ω,P)) :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_values s G hf.measurable c n).comp measurable_prodMk_left).aemeasurable).mpr inferInstance
  have hw (ω : ℕ → S) (h : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin k)) ℝ, Tendsto (fun n => ∫ v, g v ∂(speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => values s G f c n (ω,P)) atTop (𝓝 (∫ v, g v ∂limitLaw s G P₀ f c))) :
      Tendsto (fun n => marginGap s G P₀ f c n ω) atTop (𝓝 0) := by
    unfold marginGap
    simp only [map_coordVec_bridgeProcess_eq_map_values hf]
    have := fun n => hp n ω
    exact tendsto_dBL h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ae_of_all _ fun ω => hw ω fun g => ?_
    refine tendsto_const_nhds.congr fun n => ?_
    have h₁ (μ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure μ] : ∫ v, g v ∂μ = g 0 := by
      rw [integral_congr_ae (ae_of_all μ fun v => congrArg g (Subsingleton.elim v 0))]
      simp
    have := hp n ω
    rw [h₁,h₁]
  · have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    let E (x : S) : ℝ := ∑ j, abs (f (c j) x)
    have hE (μ : Measure S) (h : ∀ t, MemLp (f t) 2 μ) : MemLp E 2 μ := memLp_finsetSum _ fun j _ => (h (c j)).abs
    have he : Envelope E (fun j => f (c j)) G :=
      ⟨fun j => hf.measurable _,Finset.measurable_fun_sum _ fun j _ => continuous_abs.measurable.comp (hf.measurable _),fun j x => Finset.single_le_sum (f := fun j => abs (f (c j) x)) (fun i _ => abs_nonneg _) (Finset.mem_univ j),
        fun x => Finset.sum_nonneg fun j _ => abs_nonneg _,hE G hf.square⟩
    obtain ⟨W,hW,-,hm,h⟩ := finite_bernstein_vonMises P₀ s he (hE P₀ hl)
    filter_upwards [h] with ω hω
    refine hw ω fun g => ?_
    have h₁ := (hω.map (continuous_coordVec (id : Fin k → Fin k))) g
    rw [hm k id] at h₁
    refine h₁.congr fun n => ?_
    have h₂ (P : ProbabilityMeasure S) : coordVec id (bridgeProcess s G (fun j => f (c j)) ω n P) = values s G f c n (ω,P) :=
      congrArg (WithLp.toLp 2) (funext fun j => toLInf_apply (f := fun j => √(n : ℝ)*(atMeasure (f (c j)) P-sampleCenter s G (f (c j)) ω n)) (finite_range _).bddAbove j)
    have h₃ : Measurable fun P => values s G f c n (ω,P) := (measurable_values s G hf.measurable c n).comp measurable_prodMk_left
    simp only [h₂]
    rw [outerExp_eq_integral (isBoundedMap_comp g _) (g.continuous.measurable.comp h₃),integral_map h₃.aemeasurable g.continuous.aestronglyMeasurable]

/-- The laws of finitely many values converge in probability. -/
theorem tendsto_measure_canonLaw_setOf_lt [StandardBorelSpace S] (s : StickParameters)
    (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀) {k : ℕ} (c : Fin k → T) {ε : ℝ}
      (hε : 0 < ε) :
        Tendsto (fun n => canonLaw P₀ {ω | ε < marginGap s G P₀ f c n ω}) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (marginGap s G P₀ f c n) := by
    unfold marginGap
    simp only [map_coordVec_bridgeProcess_eq_map_values hf]
    have hp (ω : ℕ → S) : IsProbabilityMeasure ((speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)).map fun P => values s G f c n (ω,P)) :=
      (Measure.isProbabilityMeasure_map_iff ((measurable_values s G hf.measurable c n).comp measurable_prodMk_left).aemeasurable).mpr inferInstance
    exact measurable_dBL_of_measurable (measurable_law s hf.measurable c n) _
  have h₁ : ∀ᵐ ω ∂canonLaw P₀, Tendsto (fun n => ENNReal.ofReal (marginGap s G P₀ f c n ω)) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_marginGap s hf hl c] with ω hω
    have h₂ := ENNReal.tendsto_ofReal hω
    rwa [ENNReal.ofReal_zero] at h₂
  refine (DataPaths.tendsto_exceed (fun n => ENNReal.measurable_ofReal.comp (hm n)) h₁
      (ENNReal.ofReal_pos.mpr hε)).congr fun n => congrArg _ (ext fun ω => ?_)
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le

end NonparametricBayes.MeanPosterior
end

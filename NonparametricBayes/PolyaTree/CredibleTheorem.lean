/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CredibleSet

/-! # Coverage, credibility, and diameter of the credible set
Castillo and Mismer, arXiv:1911.12106v2, Theorem 4, (40)–(42), p. 15 of the PDF, with its proof on pp. 24–27. The assumptions on the weights and on the envelope are those that the proof uses. The two choices in the paper are treated in `CredibleSchedules`. In the notation of the source, p = 1 − γ, c = m₀, C = m₁, and H = M.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {code : X → ℕ → Bool} {α α₀ H c C κ ε p : ℝ}
  {w : ℕ → ℕ → unitInterval} {v u : ℕ → ℝ} {m L : ℕ → ℕ} {j₀ : ℕ} {Γ : ℕ → Measure (ProbabilityMeasure X)}
  {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)}

/-- The self-similar densities in the Haar ball with bounds `c` and `C`. -/
def SelfSimilarClass (μ : Measure X) (code : X → ℕ → Bool) (α H c C ε : ℝ) (j₀ : ℕ) : Set (X → ℝ) :=
  {f | HaarRegular μ code f α H c C ∧ SelfSimilar μ code f α ε j₀}

/-- The coverage converges to `p`, uniformly over the class. The probability is an outer probability in form, and no lemma here states that the event is measurable. -/
def UniformCoverage (μ : Measure X) (F : Set (X → ℝ)) (A : ∀ n : ℕ, (Fin n → X) → Set (ProbabilityMeasure X)) (p : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f ∈ F, ∀ h : IsProbabilityMeasure (profileLaw μ f),
    |(sampleLaw (profileLaw μ f) n).real {y | (⟨profileLaw μ f,h⟩ : ProbabilityMeasure X) ∈ A n y}-p| ≤ η

/-- The posterior probability converges to `p` in probability, uniformly over the class. -/
def UniformCredibility (μ : Measure X) (F : Set (X → ℝ)) (S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X))
    (A : ∀ n : ℕ, (Fin n → X) → Set (ProbabilityMeasure X)) (p : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f ∈ F, sampleLaw (profileLaw μ f) n {y | ¬|(S n y).real (A n y)-p| ≤ η} ≤ ENNReal.ofReal η

/-- The diameter in the uniform distance of the densities is of order `r` in probability, uniformly over the class. -/
def UniformDiameter (μ : Measure X) (F : Set (X → ℝ)) (A : ∀ n : ℕ, (Fin n → X) → Set (ProbabilityMeasure X)) (r : ℕ → ℝ) : Prop :=
  ∃ M > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f ∈ F, sampleLaw (profileLaw μ f) n
    {y | ¬∀ q ∈ A n y, ∀ q' ∈ A n y, DensityClose μ (q : Measure X) q' (M*r n)} ≤ ENNReal.ofReal η

variable [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (Γ n)] [∀ n, IsMarkovKernel (S n)]

/-- Closeness of the dyadic means at every depth gives closeness of the densities. -/
theorem densityClose_means (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool)
    {q q' : ProbabilityMeasure X} (hq : (q : Measure X) ≪ μ) (hq' : (q' : Measure X) ≪ μ) {δ : ℝ}
    (h : ∀ (j : ℕ) (x : ℕ → Bool), |dyadicMean ((q' : Measure X).map code) j x-dyadicMean ((q : Measure X).map code) j x| ≤ δ) :
    DensityClose μ (q : Measure X) q' δ := by
  have hi : IsProbabilityMeasure ((q : Measure X).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hi' : IsProbabilityMeasure ((q' : Measure X).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  refine densityClose_coded_event hc hg hq hq' ?_
  rw [hμ]
  refine densityClose_of_prefix (by rw [← hμ]; exact hq.map hc) (by rw [← hμ]; exact hq'.map hc) fun l => ?_
  obtain ⟨x,hx⟩ := binaryCell_nonempty l
  have h₁ := h l.length x
  have hx₁ : pathNode x l.length = l := hx
  rwa [dyadicMean,dyadicMean,hx₁] at h₁

/-- The cutoff is above the depth of the tree. -/
theorem eventually_cut_shallow_le {G : ℝ} (hα : 0 < α) (hG : 0 < G) {J : ℕ → ℕ}
    (hJ : ∀ᶠ n : ℕ in atTop, cutSize α G (log n/n) ≤ 2^J n ∧ (2:ℝ)^J n ≤ 2*cutSize α G (log n/n)) (hL : DeepEnough L) :
    ∀ᶠ n : ℕ in atTop, J n ≤ L n := by
  have hγ : 0 < 1/(1+2*α) := by positivity
  have hγ₁ : 1/(1+2*α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  filter_upwards [hJ,hL _ hγ₁,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2^(1+2*α)*G),eventually_ge_atTop 2]
    with n h₁ h₂ h₃ h₄
  have hn : (1:ℝ) < n := by exact_mod_cast h₄
  have hn₀ : (0:ℝ) < n := by linarith
  have hl : 0 < log n := log_pos hn
  refine ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (lt_of_le_of_lt (h₁.2.trans ?_) h₂)).le
  have e : 2 = ((2:ℝ)^(1+2*α))^(1/(1+2*α)) := by rw [← rpow_mul two_pos.le,mul_one_div_cancel (by linarith),rpow_one]
  have h₅ : 2*cutSize α G (log n/n) = (2^(1+2*α)*(G/(log n/n)))^(1/(1+2*α)) := by
    rw [mul_rpow (by positivity) (by positivity),← e]
    rfl
  rw [h₅]
  refine rpow_le_rpow (by positivity) ?_ hγ.le
  change 2^(1+2*α)*G ≤ log n at h₃
  rw [div_div_eq_mul_div,mul_div_assoc',div_le_iff₀ hl]
  nlinarith

/-- Coverage, credibility, and diameter under general conditions on the weights and the envelope. -/
theorem credible_set {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ α) (hc₀ : 0 < c) (hC : c ≤ C) (hε : 0 < ε) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hm₁ : Tendsto m atTop atTop) (hw₁ : ∀ n, ∀ k, L n < k → w n k = 0)
    (hv : GapEnvelope v m L) (hL₁ : Tendsto L atTop atTop) (hL₂ : DeepEnough L)
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0)) (hu : Tendsto u atTop atTop)
    (hV : ∃ A > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ 2*log n → v k ≤ A*√(log n)*u n)
    (hΓ : ∀ n, (Γ n).map (lawCode code) = nodeLawPrior (spikeTree (w n) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) (hp : p ∈ Ioo (0:ℝ) 1) :
    UniformCoverage μ (SelfSimilarClass μ code α H c C ε j₀) (fun n y => credibleSet μ code v α₀ (L n) p (u n) y (S n y)) p ∧
      UniformDiameter μ (SelfSimilarClass μ code α H c C ε j₀) (fun n y => credibleSet μ code v α₀ (L n) p (u n) y (S n y))
        (fun n => u n*holderSupRate α n) ∧
      UniformCredibility μ (SelfSimilarClass μ code α H c C ε j₀) S (fun n y => credibleSet μ code v α₀ (L n) p (u n) y (S n y)) p := by
  have hα : 0 < α := hα₀.trans_le hα₁
  let C₁ := max C (H/(2*c))
  have hC₁ : c ≤ C₁ := hC.trans (le_max_left _ _)
  have hC₀ : 0 < C₁ := hc₀.trans_le hC₁
  obtain ⟨κ₀,hκ₀,ht⟩ :=
      exists_beta_thick ha (η := c/(4*C₁)) (by positivity)
        (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hB : BridgeGaps v α c C₁ :=
      bridgeGaps_slab (a := a) fun ε hε => exists_measure_slabUniformLaw_le hα hc₀ hC₀ ha hκ₀ ht hκ
        hw hm hm₁ hv hL₁ hL hε
  have hG : SampleGaps v L α c C₁ := sample_gaps hα hC₀ hv hL₂ hL
  have hU : UniformWeakLimit μ code S v L α H c C :=
      uniformWeakLimit_spike_tree_bridge ha hc hg hμ hα hc₀ hC hκ hw hm hm₁ hw₁ hv hL₁ hL hΓ hS
  have hv₁ : ∀ᶠ k in atTop, 1 ≤ v k := by
    filter_upwards [hv.root 1,eventually_ge_atTop 1] with k h₁ h₂
    have : (1:ℝ) ≤ √k := Real.one_le_sqrt.mpr (by exact_mod_cast h₂)
    linarith
  obtain ⟨T,hT,M,hM,hR⟩ :=
      exists_posterior_regularity (H := H) (j₀ := j₀) ha hc hg hμ hα₀ hα₁ hc₀ hC hε hκ hw hm hw₁ hL
        hΓ hS
  have hu₁ := hu.eventually_ge_atTop M
  refine ⟨fun η hη => ?_,?_,fun η hη => ?_⟩
  · filter_upwards [ball_coverage hc hμ hα hc₀ hv.pos hv₁ hL₁ hB hG hU hp (half_pos hη),hR (η/2) (half_pos hη),hu₁] with n h₁ h₂ h₃ f hf h
    have h₄ := h₁ f hf.1
    have h₅ := h₂ f hf.1 hf.2
    let P := sampleLaw (profileLaw μ f) n
    let q : ProbabilityMeasure X := ⟨profileLaw μ f,h⟩
    let B := {y : Fin n → X | ¬((∀ k : ℕ, (k:ℝ) ≤ L n/α₀ → k*|posteriorRegularity code n (S n y)-α| ≤ T) ∧
      HaarBounded (binaryMass ((profileLaw μ f).map code)) α₀ (L n) (posteriorRegularity code n (S n y)) M ∧
      S n y {q | ¬HaarBounded (binaryMass ((q : Measure X).map code)) α₀ (L n) (posteriorRegularity code n (S n y)) M} ≤
        ENNReal.ofReal (η/2))}
    have h₆ : P.real B ≤ η/2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h₅
    have h₇ : P.real {y | q ∈ credibleSet μ code v α₀ (L n) p (u n) y (S n y)} ≤ P.real {y | q ∈ credibleBall code v (L n) p y (S n y)} :=
      measureReal_mono fun y hy => hy.2.1
    have h₈ : P.real {y | q ∈ credibleBall code v (L n) p y (S n y)} ≤
        P.real {y | q ∈ credibleSet μ code v α₀ (L n) p (u n) y (S n y)}+P.real B := by
      refine (measureReal_mono fun y hy => ?_).trans (measureReal_union_le _ _)
      by_cases hb : y ∈ B
      · exact Or.inr hb
      · have hb₁ := not_not.mp hb
        exact Or.inl ⟨withDensity_absolutelyContinuous _ _,hy,fun l => (hb₁.2.1 l).trans h₃⟩
    have h₉ := abs_le.mp h₄
    change -(η/2) ≤ P.real {y | q ∈ credibleBall code v (L n) p y (S n y)}-p ∧ P.real {y | q ∈ credibleBall code v (L n) p y (S n y)}-p ≤ η/2 at h₉
    change |P.real {y | q ∈ credibleSet μ code v α₀ (L n) p (u n) y (S n y)}-p| ≤ η
    rw [abs_le]
    constructor <;> linarith [h₉.1,h₉.2]
  · obtain ⟨A,hA,hV⟩ := hV
    obtain ⟨M₂,hM₂,hr⟩ := exists_radius_bound hc hμ hc₀ hv.pos hB hU hp
    obtain ⟨G,hG₁,K,hK,J,hJ,hJ₁,-⟩ :=
        exists_law_selection (H := H) ha hc hg hμ hα hc₀ hC hκ hw hm hw₁ hΓ hS
    have hG₀ : 0 < G := one_pos.trans_le hG₁
    let R := √(2*G^(1/(1+2*α)))
    have hb : 0 < 1-(2:ℝ)^(-α) := by linarith [(dyadic_decay_mem_Ioo hα).2]
    have hd : 0 < 1-(2:ℝ)^(-α₀) := by linarith [(dyadic_decay_mem_Ioo hα₀).2]
    let γ := α/(1+2*α)
    have hγ : 0 < γ := by positivity
    have hγ₁ : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨6*M₂*A*R+2*2^T/(1-(2:ℝ)^(-α))+2/(1-(2:ℝ)^(-α₀)),by positivity,fun η hη => ?_⟩
    filter_upwards [hr (η/2) (half_pos hη),hR (η/2) (half_pos hη),hV,hJ₁,hJ.eventually (gt_mem_nhds one_pos),hL₂ γ hγ₁,
      hu.eventually_ge_atTop 0,eventually_ge_atTop 3,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ),
      eventually_cut_shallow_le hα hG₀ hJ₁ hL₂] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hJL f hf
    have hn₀ : (0:ℝ) < n := by exact_mod_cast (by lia : 0 < n)
    have hl : 1 ≤ log n := h₉
    have hz : 0 < log n/(n:ℝ) := div_pos (by linarith) hn₀
    have hrate : 0 ≤ holderSupRate α n := rpow_nonneg hz.le _
    have hJ₂ : (J n:ℝ) ≤ 2*log n := by
      have h := log_le_log (by positivity) ((lt_div_iff₀ hz).mpr h₅).le
      rw [log_pow,one_div,inv_div,log_div hn₀.ne' (by linarith)] at h
      have : 0 ≤ log (log n) := log_nonneg hl
      nlinarith [log_two_gt_d9,(J n).cast_nonneg (α := ℝ)]
    refine (measure_mono (t := {y | M₂ < credibleRadius code v (L n) p y (S n y)} ∪ _) fun y hy => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (h₁ f hf.1) (h₂ f hf.1 hf.2)).trans_eq ?_))
    swap
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
    by_contra hn'
    rw [mem_union,not_or] at hn'
    have r₁ : credibleRadius code v (L n) p y (S n y) ≤ M₂ := not_lt.mp hn'.1
    obtain ⟨r₂,-,-⟩ := not_not.mp hn'.2
    refine hy fun q hq q' hq' => densityClose_means hc hg hμ hq.1 hq'.1 fun j x => ?_
    have hi : IsProbabilityMeasure ((q : Measure X).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
    have hi' : IsProbabilityMeasure ((q' : Measure X).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
    have hV₀ : 0 ≤ A*√(log n)*u n := by positivity
    refine (abs_dyadicMean_le_sqrt (M := 2*M₂) (V := A*√(log n)*u n) (n := n) (J := J n) hα hα₀ h₇
        (by positivity) hV₀ (Nat.pos_of_ne_zero (by rintro rfl; norm_num at h₈)) r₂ (fun l hl => ?_)
      hq'.2.2 hq.2.2 j x).trans ?_
    · have g₁ := hq'.2.1 l
      have g₂ := hq.2.1 l
      have g₃ : l.length ≤ L n := hl.le.trans hJL
      rw [lawHaar,ite_eq_left g₃,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at g₁ g₂
      have g₄ : v l.length ≤ A*√(log n)*u n := h₃ _ ((Nat.cast_le.mpr hl.le).trans hJ₂)
      have g₅ : credibleRadius code v (L n) p y (S n y)*v l.length ≤ M₂*(A*√(log n)*u n) :=
        mul_le_mul r₁ g₄ (hv.pos _).le hM₂.le
      have g₆ := abs_sub_le (haarMass (binaryMass ((q' : Measure X).map code)) l) (empiricalHaar (fun i => code (y i)) l)
        (haarMass (binaryMass ((q : Measure X).map code)) l)
      rw [abs_sub_comm (empiricalHaar _ _)] at g₆
      have g₇ := mul_le_mul_of_nonneg_left g₆ (sqrt_nonneg (n:ℝ))
      change √n*|haarMass (binaryMass ((q' : Measure X).map code)) l-_| ≤ _ at g₁
      change √n*|haarMass (binaryMass ((q : Measure X).map code)) l-_| ≤ _ at g₂
      linarith
    · have s₁ : √(log n)*√(2^J n/n) ≤ R*holderSupRate α n := by
        rw [← sqrt_mul (by linarith)]
        refine (le_of_eq (congrArg _ ?_)).trans (cut_variance_le hα hG₀ hz h₄.2)
        ring
      have s₂ : ((2:ℝ)^(-α))^J n ≤ holderSupRate α n :=
        (cut_power_le hG₀ hz h₄.1 hα.le).trans
          (rpow_le_rpow (by positivity) (div_le_self hz.le hG₁) hγ.le)
      have s₃ : (1/2:ℝ)^L n ≤ holderSupRate α n := by
        rw [one_div,inv_pow]
        refine (inv_anti₀ (by positivity) h₆.le).trans ?_
        rw [← inv_rpow hn₀.le]
        refine rpow_le_rpow (by positivity) ?_ hγ.le
        rw [inv_eq_one_div]
        gcongr
      have t₁ : 3*(2*M₂)*(A*√(log n)*u n)*√(2^J n/n) ≤ 6*M₂*A*u n*(R*holderSupRate α n) := by
        calc _ = 6*M₂*A*u n*(√(log n)*√(2^J n/n)) := by ring
          _ ≤ _ := by gcongr
      have t₂ : 2*u n*2^T*(((2:ℝ)^(-α))^J n/(1-(2:ℝ)^(-α))) ≤ 2*u n*2^T*(holderSupRate α n/(1-(2:ℝ)^(-α))) := by gcongr
      have t₃ : 2*u n*((1/2)^L n/(1-(2:ℝ)^(-α₀))) ≤ 2*u n*(holderSupRate α n/(1-(2:ℝ)^(-α₀))) := by gcongr
      calc _ ≤ 6*M₂*A*u n*(R*holderSupRate α n)+2*u n*2^T*(holderSupRate α n/(1-(2:ℝ)^(-α)))+
            2*u n*(holderSupRate α n/(1-(2:ℝ)^(-α₀))) := by linarith
        _ = _ := by ring
  · have hN (n : ℕ) (f : X → ℝ) (hf : HaarRegular μ code f α H c C) :=
      ae_ae_absolutelyContinuous_and_weightedNull_lawHaar ha hc hg hμ hw₁ hΓ hS hv.pos n hf
    filter_upwards
      [eventually_multiscale_ball_content_le hc hμ hc₀ hv.pos hB hU
        (fun n f hf => (hN n f hf).mono fun y hy => hy.mono fun q hq => hq.2) hp
      (η := η/2) (half_pos hη),hR (η/2) (half_pos hη),hu₁] with n h₁ h₂ h₃ f hf
    refine (measure_mono_ae (t := {y | ¬|(S n y).real (credibleBall code v (L n) p y (S n y))-p| ≤ η/2} ∪ _) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (h₁ f hf.1) (h₂ f hf.1 hf.2)).trans_eq ?_))
    swap
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
    filter_upwards [hN n f hf.1] with y hy hy₁
    by_contra hn'
    rw [mem_union,not_or] at hn'
    have r₁ := abs_le.mp (not_not.mp hn'.1)
    obtain ⟨-,-,r₂⟩ := not_not.mp hn'.2
    refine hy₁ ?_
    let D := {q : ProbabilityMeasure X | ¬HaarBounded (binaryMass ((q : Measure X).map code)) α₀ (L n) (posteriorRegularity code n (S n y)) M}
    have r₃ : (S n y).real D ≤ η/2 := ENNReal.toReal_le_of_le_ofReal (by positivity) r₂
    have r₄ : (S n y).real (credibleSet μ code v α₀ (L n) p (u n) y (S n y)) ≤ (S n y).real (credibleBall code v (L n) p y (S n y)) :=
      measureReal_mono fun q hq => hq.2.1
    have r₅ : (S n y).real (credibleBall code v (L n) p y (S n y)) ≤ (S n y).real (credibleSet μ code v α₀ (L n) p (u n) y (S n y))+(S n y).real D := by
      refine (ENNReal.toReal_mono (by finiteness) (measure_mono_ae (t := credibleSet μ code v α₀ (L n) p (u n) y (S n y) ∪ D) ?_)).trans
        (measureReal_union_le _ _)
      filter_upwards [hy] with q hq hq₁
      by_cases hd : q ∈ D
      · exact Or.inr hd
      · exact Or.inl ⟨hq.1,hq₁,fun l => (not_not.mp hd l).trans h₃⟩
    rw [abs_le]
    constructor <;> linarith [r₁.1,r₁.2]

end NonparametricBayes

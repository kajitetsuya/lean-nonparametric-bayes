/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeBridgeTheorem
public import NonparametricBayes.PolyaTree.BridgeNormLaw

/-! # Coverage of the multiscale credible ball
Castillo and Mismer, arXiv:1911.12106v2, (25), p. 11, (30), p. 13, and Theorem 4, p. 15 of the PDF, with its proof on p. 24. The credibility level `p` is 1 − γ in the source. The ball is centered at the smoothed empirical measure, and its radius is a quantile of the posterior law of the distance to the center. A uniform weak limit of the posterior and uniformly small tails give coverage and posterior content close to the nominal level and a radius of order one over the root of the sample size, uniformly over the class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open FractionalPosterior

attribute [local instance] isProbabilityMeasure_normalRows

theorem bddAbove_range_abs_div {r x : List Bool → ℝ} (hr : ∀ l, 0 < r l) {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ l : List Bool, N ≤ l.length → |x l| ≤ B*r l) : BddAbove (range fun l => |x l|/r l) := by
  obtain ⟨A,hA⟩ := bddAbove_range_abs_projectTest_div hr (shortWords N) x
  refine ⟨A+B,?_⟩
  rintro _ ⟨l,rfl⟩
  have h₁ := (div_le_iff₀ (hr l)).mp (hA ⟨l,rfl⟩)
  refine (div_le_iff₀ (hr l)).mpr ?_
  have h₂ := abs_sub_abs_le_abs_sub (x l) (projectTest (shortWords N) x l)
  linarith [abs_sub_projectTest_le hB hr h l]

variable {v : ℕ → ℝ} {α c C : ℝ} {L : ℕ → ℕ}

/-- The norm of the bridge is uniformly tight over the class. -/
theorem bridge_tight (hv : ∀ k, 0 < v k) (hc : 0 < c) (hB : BridgeGaps v α c C) {η : ℝ} (hη : 0 < η) :
    ∃ M > (0:ℝ), ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C → 1-η ≤ bridgeCDF v P M := by
  by_contra hn
  push Not at hn
  choose P hP hP₁ hρ using fun k : ℕ => hn (k+1:ℝ) (by positivity)
  obtain ⟨Q,hQ,hQ₁,φ,hφ,hl⟩ := exists_class_compact hc hP hP₁
  have hi (n : ℕ) : IsProbabilityMeasure (P (φ n)) := hP _
  have h₁ := tendsto_bridge_norm (P := fun n => P (φ n)) hv hc hB (fun n => hP₁ _) hQ₁ hl
  have h₂ :=
      eventually_abs_cdf_le h₁ (measure_law_singleton_eq_zero hv hc hB hQ₁) (ε := η/4)
        (by positivity)
  have h₃ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
  have h₄ := (tendsto_cdf_atTop (law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) Q) : Measure ℝ)).comp
    (tendsto_atTop_add_const_right _ (1:ℝ) h₃)
  obtain ⟨n,h₅,h₆⟩ := (h₂.and (h₄.eventually (lt_mem_nhds (show 1-η/4 < 1 by linarith)))).exists
  have h₇ := (abs_le.mp (h₅ ((φ n:ℕ)+1:ℝ))).1
  rw [cdf_law_eq (measurable_bridgeNorm (P (φ n)))] at h₇
  have h₈ := hρ (φ n)
  change bridgeCDF v (P (φ n)) _ < _ at h₈
  change _ ≤ bridgeCDF v (P (φ n)) _-_ at h₇
  change 1-η/4 < cdf _ ((φ n:ℕ)+1:ℝ) at h₆
  linarith

/-- A tail bound for the bridge coefficients carries over from the slab source to a normal source. -/
theorem bridgeGaps_slab {a : Bool → ℝ≥0}
    (h : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P],
      RegularPathTruth P α c C →
    slabUniformLaw a
      {s | ¬∀ l : List Bool, N ≤ l.length → |bridgeHaar P (normalArray s) l| ≤ ε*v l.length} ≤
        ENNReal.ofReal ε) :
    BridgeGaps v α c C := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun P _ hP => (le_of_eq ?_).trans (hN P hP)⟩
  have hm : MeasurableSet {z : List Bool → Bool → ℝ | ∀ l : List Bool, N ≤ l.length → |bridgeHaar P z l| ≤ ε*v l.length} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_bridgeHaar P l)) measurable_const
  have hs : normalRows (List Bool) = (slabUniformLaw a).map normalArray :=
      (slabUniformLaw_normal_eq a).symm
  rw [hs]
  exact Measure.map_apply measurable_normalArray hm.compl

/-- The tails of the sampling error, including the coefficients that are estimated by zero. -/
theorem sample_gaps {m : ℕ → ℕ} (hα : 0 < α) (hC : 0 < C) (hv : GapEnvelope v m L) (hL₁ : DeepEnough L)
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0)) : SampleGaps v L α c C := by
  intro ε hε
  obtain ⟨N₁,h₁⟩ := exists_eventually_empirical_gap_le (α := α) (c := c) hC hv hL hε
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp ((hv.root (2*C^2/ε)).and (eventually_ge_atTop 1))
  refine ⟨max N₁ N₂,?_⟩
  have hβ : 1/(1+2*α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  filter_upwards [h₁,hL₁ _ hβ] with n h₃ h₄ P _ hP
  have h₅ : (n:ℝ)*(((2:ℝ)^(-α))^L n)^2/2^L n ≤ 1 := by
    have h := rpow_le_rpow (by positivity) h₄.le (show 0 ≤ 1+2*α by linarith)
    rw [← rpow_mul (Nat.cast_nonneg n),one_div_mul_cancel (by linarith),rpow_one,← rpow_natCast,← rpow_mul two_pos.le] at h
    have e : ((2:ℝ)^(-α))^L n = (2:ℝ)^(-α*L n) := by rw [← rpow_natCast,← rpow_mul two_pos.le]
    rw [e,← rpow_natCast (2:ℝ) (L n),← rpow_natCast ((2:ℝ)^(-α*L n)),← rpow_mul two_pos.le,mul_div_assoc,← rpow_sub two_pos]
    calc _ ≤ (2:ℝ)^((L n:ℝ)*(1+2*α))*2^(-α*L n*(2:ℕ)-L n) := by gcongr
      _ = 1 := by
          rw [← rpow_add two_pos,← rpow_zero 2]
          congr 1
          push_cast
          ring
  refine (h₃ P hP).trans' (measure_mono fun y hy hy₁ => hy fun l hl => ?_)
  by_cases hl₁ : l.length ≤ L n
  · rw [sampleHaar,ite_eq_left hl₁,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact hy₁ l ((le_max_left _ _).trans hl) hl₁
  · rw [sampleHaar,ite_eq_right hl₁,zero_sub,mul_neg,abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    have h₆ := hP.haar_deep_le hα hC.le h₅ l (not_le.mp hl₁).le
    obtain ⟨h₇,h₈⟩ := h₂ l.length ((le_max_right _ _).trans hl)
    rw [sqrt_one,mul_one] at h₆
    have h₉ : (1:ℝ) ≤ √l.length := Real.one_le_sqrt.mpr (by exact_mod_cast h₈)
    calc _ ≤ 2*C^2 := h₆
      _ = ε*(2*C^2/ε*1) := by field_simp
      _ ≤ ε*(2*C^2/ε*√l.length) := by gcongr
      _ ≤ _ := by gcongr

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {code : X → ℕ → Bool} {H : ℝ}
  {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (S n)]

/-- The distance to the center, multiplied by the root of the sample size. -/
def centerNorm (code : X → ℕ → Bool) (v : ℕ → ℝ) {n : ℕ} (L : ℕ) (y : Fin n → X) (q : ProbabilityMeasure X) : ℝ :=
  weightedNorm (fun l : List Bool => v l.length) (lawHaar (fun i => code (y i)) L (lawCode code q))

theorem measurable_centerNorm (hc : Measurable code) {n : ℕ} (L : ℕ) (y : Fin n → X) : Measurable (centerNorm code v L y) :=
  measurable_weightedNorm fun l => (measurable_lawHaar _ L l).comp (measurable_lawCode hc)

/-- The posterior quantile at level `p` of the scaled distance to the center, as in (30) of the source with p = 1 − γ. -/
def credibleRadius (code : X → ℕ → Bool) (v : ℕ → ℝ) {n : ℕ} (L : ℕ) (p : ℝ) (y : Fin n → X) (R : Measure (ProbabilityMeasure X)) : ℝ :=
  inverseCDF (R.map (centerNorm code v L y)) p

/-- The laws whose scaled Haar errors are within the radius at every scale. -/
def credibleBall (code : X → ℕ → Bool) (v : ℕ → ℝ) {n : ℕ} (L : ℕ) (p : ℝ) (y : Fin n → X) (R : Measure (ProbabilityMeasure X)) :
    Set (ProbabilityMeasure X) :=
  {q | ∀ l : List Bool, |lawHaar (fun i => code (y i)) L (lawCode code q) l| ≤ credibleRadius code v L p y R*v l.length}

/-- The posterior distribution function of the distance is uniformly close to that of the norm of the bridge. -/
theorem eventually_posterior_uniform_le (hc : Measurable code) (hμ : μ.map code = uniformPaths Bool)
    (hc₀ : 0 < c) (hv : ∀ k, 0 < v k)
    (hB : BridgeGaps v α c (max C (H/(2*c)))) (hU : UniformWeakLimit μ code S v L α H c C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C → sampleLaw (profileLaw μ f) n
      {y | ¬∀ ρ, |cdf ((S n y).map (centerNorm code v (L n) y)) ρ-bridgeCDF v ((profileLaw μ f).map code) ρ| ≤ η} ≤ ENNReal.ofReal η := by
  obtain ⟨δ,hδ,hδ₁,hm⟩ := exists_bridge_modulus hv hc₀ hB (half_pos hη)
  let ε := min η (η/2*δ)
  have hε : 0 < ε := lt_min hη (by positivity)
  filter_upwards [hU ε hε] with n h₁ f hf
  have hi := hf.density.isProbabilityMeasure_profileLaw
  have hi₁ : IsProbabilityMeasure ((profileLaw μ f).map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  refine (measure_mono fun y hy => ?_).trans ((h₁ f hf).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  by_contra hs
  refine hy fun ρ => ?_
  have h₂ :=
      separated_uniform_le hv
        (fun l => (measurable_lawHaar (fun i => code (y i)) (L n) l).comp (measurable_lawCode hc))
          hδ hδ₁
    (hm _ (hf.regularPathTruth_map_profileLaw hc hμ hc₀)) hs ρ
  have h₃ : ε/δ ≤ η/2 := (div_le_iff₀ hδ).mpr (min_le_right _ _)
  have h₄ : cdf ((S n y).map (centerNorm code v (L n) y)) ρ = (S n y).real {q | centerNorm code v (L n) y q ≤ ρ} := by
    have : IsProbabilityMeasure ((S n y).map (centerNorm code v (L n) y)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_centerNorm hc _ _).aemeasurable).mpr inferInstance
    rw [cdf_eq_real]
    exact map_measureReal_apply (measurable_centerNorm hc _ _) measurableSet_Iic
  rw [h₄]
  exact h₂.trans (by linarith)

/-- A regular truth is in the ball exactly when its scaled distance is at most the radius. -/
theorem abs_sampleHaar_le_iff_weightedNorm_le (hα : 0 < α) (hv : ∀ k, 0 < v k)
    (hv₁ : ∀ᶠ k in atTop, 1 ≤ v k) {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hc₀ : 0 < c) (hP : RegularPathTruth P α c C) {n : ℕ} (y : TreeData n) (k : ℕ) (ρ : ℝ) :
    (∀ l : List Bool, |sampleHaar P y k l| ≤ ρ*v l.length) ↔
      weightedNorm (fun l : List Bool => v l.length) (sampleHaar P y k) ≤ ρ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv₁
  refine (weightedNorm_le_iff (fun l => hv _)
      (bddAbove_range_abs_div (fun l => hv _) (N := max N (k+1)) (B := √n*(2*C^2)) (by positivity)
        fun l hl => ?_)).symm
  have h₁ : ¬l.length ≤ k := by have := (le_max_right _ _).trans hl; omega
  have h₂ := hN _ ((le_max_left _ _).trans hl)
  have hC : 0 ≤ C := hc₀.le.trans ((hP []).1.1.trans (hP []).1.2)
  obtain ⟨hb₀,hb₁⟩ : (2:ℝ)^(-α) ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  have h₃ : |haarMass (binaryMass P) l| ≤ 2*C^2 := by
    refine (hP.haar_decay_le hC l).trans
        (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (by positivity)))
    exact (pow_le_one₀ hb₀.le hb₁.le).trans (one_le_pow₀ (Real.one_le_sqrt.mpr one_le_two))
  rw [sampleHaar,ite_eq_right h₁,zero_sub,mul_neg,abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  calc √n*|haarMass (binaryMass P) l| ≤ √n*(2*C^2)*1 := by rw [mul_one]; gcongr
    _ ≤ _ := by gcongr

/-- Uniform coverage of the credible ball. The probability is an outer probability in form, and no lemma here states that the event is measurable. -/
theorem ball_coverage (hc : Measurable code) (hμ : μ.map code = uniformPaths Bool) (hα : 0 < α) (hc₀ : 0 < c) (hv : ∀ k, 0 < v k)
    (hv₁ : ∀ᶠ k in atTop, 1 ≤ v k) (hL : Tendsto L atTop atTop) (hB : BridgeGaps v α c (max C (H/(2*c))))
    (hS : SampleGaps v L α c (max C (H/(2*c)))) (hU : UniformWeakLimit μ code S v L α H c C) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : X → ℝ) (hf : HaarRegular μ code f α H c C),
      |(sampleLaw (profileLaw μ f) n).real
        {y | (⟨profileLaw μ f,hf.density.isProbabilityMeasure_profileLaw⟩ : ProbabilityMeasure X) ∈
        credibleBall code v (L n) p y (S n y)}-p| ≤ η := by
  filter_upwards
      [eventually_posterior_uniform_le hc hμ hc₀ hv hB hU (η := η/3) (by positivity),
        eventually_sample_uniform_le hv hc₀ hB hS hL (η := η/3) (by positivity)]
    with n h₁ h₂ f hf
  have hi := hf.density.isProbabilityMeasure_profileLaw
  let T := profileLaw μ f
  have hT : IsProbabilityMeasure T := hi
  have hi₁ : IsProbabilityMeasure (T.map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hP := hf.regularPathTruth_map_profileLaw hc hμ hc₀
  let E := fun (y : Fin n → X) (i : Fin n) => code (y i)
  have he : Measurable E := Measurable.of_eval fun _ => hc.comp (measurable_pi_apply _)
  have hE : (sampleLaw T n).map E = sampleLaw (T.map code) n :=
    Measure.pi_map_pi (μ := fun _ : Fin n => T) (f := fun _ => code) fun _ => hc.aemeasurable
  let G : Measure ℝ := law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) (T.map code))
  have hG : IsProbabilityMeasure G := (law _ _).2
  have hg (ρ : ℝ) : cdf G ρ = bridgeCDF v (T.map code) ρ := cdf_law_eq _ ρ
  let W := fun y : Fin n → X => weightedNorm (fun l : List Bool => v l.length) (sampleHaar (T.map code) (E y) (L n))
  have hW : Measurable W := (measurable_sampleNorm _ _ _).comp he
  have h₃ :=
      quantile_coverage (P := sampleLaw T n) (G := G)
        (cdf_continuous (measure_law_singleton_eq_zero hv hc₀ hB hP)) hW
    (Q := fun y => (S n y).map (centerNorm code v (L n) y)) (e := η/3) (d := η/3) (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (by simp_rw [hg]; exact h₁ f hf)) (fun ρ => by
        rw [hg]
        have h₄ := h₂ (T.map code) hP ρ
        rw [← hE,map_measureReal_apply he (measurableSet_le (measurable_sampleNorm _ _ _) measurable_const)] at h₄
        exact h₄) hp
  have h₅ :
      {y | (⟨T,hf.density.isProbabilityMeasure_profileLaw⟩ : ProbabilityMeasure X) ∈ credibleBall
        code v (L n) p y (S n y)} =
      {y | W y ≤ inverseCDF ((S n y).map (centerNorm code v (L n) y)) p} := by
    ext y
    refine Iff.trans (forall_congr' fun l => ?_)
        (abs_sampleHaar_le_iff_weightedNorm_le hα hv hv₁ hc₀ hP (E y) (L n) _)
    have h₆ :
        |lawHaar (E y) (L n) (lawCode code ⟨T,hf.density.isProbabilityMeasure_profileLaw⟩) l| =
          |sampleHaar (T.map code) (E y) (L n) l| := by
      rw [lawHaar,sampleHaar,abs_mul,abs_mul,abs_sub_comm]
      rfl
    exact iff_of_eq (congrArg (· ≤ _) h₆)
  rw [h₅]
  exact h₃.trans (by linarith)

/-- The posterior probability of the ball of laws within the radius is close to the nominal level. -/
theorem eventually_multiscale_ball_content_le (hc : Measurable code)
    (hμ : μ.map code = uniformPaths Bool) (hc₀ : 0 < c) (hv : ∀ k, 0 < v k)
    (hB : BridgeGaps v α c (max C (H/(2*c)))) (hU : UniformWeakLimit μ code S v L α H c C)
    (hN : ∀ n, ∀ f : X → ℝ, HaarRegular μ code f α H c C → ∀ᵐ y ∂sampleLaw (profileLaw μ f) n, ∀ᵐ q ∂S n y,
      WeightedNull (fun l : List Bool => v l.length) (lawHaar (fun i => code (y i)) (L n) (lawCode code q)))
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C → sampleLaw (profileLaw μ f) n
      {y | ¬|(S n y).real (credibleBall code v (L n) p y (S n y))-p| ≤ η} ≤ ENNReal.ofReal η := by
  filter_upwards [eventually_posterior_uniform_le hc hμ hc₀ hv hB hU (η := η/2) (by positivity)]
      with n h₁ f hf
  have hi := hf.density.isProbabilityMeasure_profileLaw
  have hi₁ : IsProbabilityMeasure ((profileLaw μ f).map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hP := hf.regularPathTruth_map_profileLaw hc hμ hc₀
  let G : Measure ℝ := law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) ((profileLaw μ f).map code))
  have hG : IsProbabilityMeasure G := (law _ _).2
  have hg (ρ : ℝ) : cdf G ρ = bridgeCDF v ((profileLaw μ f).map code) ρ := cdf_law_eq _ ρ
  refine (measure_mono_ae ?_).trans ((h₁ f hf).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  filter_upwards [hN n f hf] with y hy hy₁ hy₂
  refine hy₁ ?_
  have hm := measurable_centerNorm (v := v) hc (L n) y
  have : IsProbabilityMeasure ((S n y).map (centerNorm code v (L n) y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h₂ :=
      abs_cdf_inverseCDF_le_two_mul (G := G)
        (cdf_continuous (measure_law_singleton_eq_zero hv hc₀ hB hP))
          (Q := (S n y).map (centerNorm code v (L n) y))
    (fun ρ => by rw [hg]; exact hy₂ ρ) hp
  have h₃ : (S n y).real (credibleBall code v (L n) p y (S n y)) =
      cdf ((S n y).map (centerNorm code v (L n) y)) (inverseCDF ((S n y).map (centerNorm code v (L n) y)) p) := by
    rw [cdf_eq_real,map_measureReal_apply hm measurableSet_Iic]
    refine measureReal_congr (hy.mono fun q hq => ?_)
    exact (weightedNorm_le_iff (fun l => hv _) (hq.bddAbove_range_abs_div fun l => hv _)).symm
  rw [h₃]
  exact h₂.trans (by linarith)

/-- The scaled radius is bounded with probability close to one. -/
theorem exists_radius_bound (hc : Measurable code) (hμ : μ.map code = uniformPaths Bool)
    (hc₀ : 0 < c) (hv : ∀ k, 0 < v k)
    (hB : BridgeGaps v α c (max C (H/(2*c)))) (hU : UniformWeakLimit μ code S v L α H c C) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C → sampleLaw (profileLaw μ f) n
      {y | M < credibleRadius code v (L n) p y (S n y)} ≤ ENNReal.ofReal η := by
  have hp₁ : 0 < 1-p := sub_pos.mpr hp.2
  obtain ⟨M,hM,hM₁⟩ := bridge_tight hv hc₀ hB (half_pos hp₁)
  refine ⟨M,hM,fun η hη => ?_⟩
  filter_upwards
      [eventually_posterior_uniform_le hc hμ hc₀ hv hB hU (η := min η ((1-p)/2))
        (lt_min hη (by positivity))] with n h₁ f hf
  have hi := hf.density.isProbabilityMeasure_profileLaw
  have hi₁ : IsProbabilityMeasure ((profileLaw μ f).map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  refine ((h₁ f hf).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans' (measure_mono fun y hy hy₁ => ?_)
  refine absurd hy (not_lt.mpr ((inverseCDF_le_iff_le_cdf _ hp M).mpr ?_))
  have h₂ := (abs_le.mp ((hy₁ M).trans (min_le_right _ _))).1
  linarith [hM₁ _ (hf.regularPathTruth_map_profileLaw hc hμ hc₀)]

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.ProbabilityLimit
import NonparametricBayes.SpeciesSampling.PosteriorForms

/-! # Printed forms of the limit theorem in probability for the Pitman–Yor posterior
Franssen and van der Vaart (2022), Theorem 1 and Corollary 2, PDF p. 5–7, and GV (2017), Lemma 14.39, p. 471. The limit covariance is written as in the paper, for a mixture of a discrete and an atomless law, for a discrete law, and for an atomless law. For an atomless law the center is a mixture of the empirical measure and the base measure. For a discrete law with few atoms of moderate size the center is the empirical measure. Each form gives convergence in probability, and convergence for almost every data sequence if the envelope is square integrable under the true law. The kernel is the posterior law if the base measure has no atoms, as in the paper.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.MeanPosterior
open PosteriorArray SpeciesSampling DistinctAverages DirichletAverages RandomMixture RandomLimit EmpiricalProcess.CubeRoot
open BridgeLimit (atMeasure)

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

theorem HasLimit.covariance [MeasurableEq S] {X : (ℕ → S) → ℕ → ProbabilityMeasure S → LInf T} {C C' : T → T → ℝ} {W : Measure (LInf T)} (h : HasLimit s G P₀ F X C W) (hC : ∀ t u, C t u = C' t u) : HasLimit s G P₀ F X C' W := by
  have h₁ : C = C' := funext fun t => funext fun u => hC t u
  rwa [← h₁]

omit hG in
theorem mean_gap_le (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n) (t : T) : √(n : ℝ)*abs (sampleCenter s G (f t) ω n-PosteriorArray.sampleMean f ω n t) ≤ s.discount*(distinctSum (fun _ => (1 : ℝ)) ω n/√n*∫ x, F x ∂G+distinctSum F ω n/√n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hK : distinctSum (fun _ => (1 : ℝ)) ω n = distinctCount (prefixSample n ω) := by
    rw [← sum_distinct]
    simp
  have h₁ : sampleCenter s G (f t) ω n-PosteriorArray.sampleMean f ω n t = s.discount*((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n)/n := by
    rw [sampleCenter_eq _ hn]
    unfold pointAverage PosteriorArray.sampleMean
    ring
  have h₂ : abs (distinctSum (f t) ω n) ≤ distinctSum F ω n := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hf.bound t x)
  have h₃ : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.integrable) (ae_of_all _ (hf.bound t))
  have h₄ : abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n) ≤ distinctCount (prefixSample n ω)*∫ x, F x ∂G+distinctSum F ω n := by
    refine (abs_sub _ _).trans (add_le_add ?_ h₂)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)
  rw [h₁,abs_div,abs_mul,abs_of_nonneg s.range.1,abs_of_pos hn',hK]
  have h₅ : √(n : ℝ)*(s.discount*abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n)/n) = s.discount*(abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n)/√n) := by
    have h₆ : √(n : ℝ)*√(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    generalize abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n) = A
    nth_rewrite 2 [← h₆]
    generalize √(n : ℝ) = z at hz
    field_simp
  rw [h₅]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h₄ hz.le).trans (le_of_eq ?_)) s.range.1
  ring

/-- The distance between the processes with two centers. -/
theorem ae_dist_bridgeProcess_le [StandardBorelSpace S] (hf : MeanEnvelope F f G) {c : ℕ → T → ℝ}
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
      (hc : ∀ t, √(n : ℝ)*abs (sampleCenter s G (f t) ω n-c n t) ≤ D) :
    ∀ᵐ P ∂speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω), dist (bridgeProcess s G f ω n P) (centeredProcess f c n P) ≤ D := by
  filter_upwards [ae_integrable_posterior_regular (s := s) (ω := ω) hf hn] with P hP
  have h₁ (t : T) : abs (√(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)-√(n : ℝ)*(atMeasure (f t) P-c n t)) ≤ D := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),show atMeasure (f t) P-sampleCenter s G (f t) ω n-(atMeasure (f t) P-c n t) = -(sampleCenter s G (f t) ω n-c n t) by ring,abs_neg]
    exact hc t
  refine toLInf_dist_le hD ⟨√(n : ℝ)*(∫ x, F x ∂(P : Measure S)+((∑ i ∈ Finset.range n, F (ω i))/n+∫ x, F x ∂G))+D,?_⟩ h₁
  rintro _ ⟨t,rfl⟩
  have h₂ : abs (√(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)) ≤ √(n : ℝ)*(∫ x, F x ∂(P : Measure S)+((∑ i ∈ Finset.range n, F (ω i))/n+∫ x, F x ∂G)) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans
          (add_le_add (norm_integral_le_of_norm_le (f := f t) hP (ae_of_all _ (hf.bound t)))
            (abs_sampleCenter_le_sum_range s hf hn ω t))) (Real.sqrt_nonneg _)
  have h₃ := h₁ t
  change abs (√(n : ℝ)*(atMeasure (f t) P-c n t)) ≤ _
  rw [abs_le] at h₂ h₃ ⊢
  constructor <;> linarith [h₂.1,h₂.2,h₃.1,h₃.2]

/-- Two processes that are close almost surely have close distances to a law. -/
theorem supBL1_le_supBL1_add {Θ D : Type*} [MeasurableSpace Θ] [PseudoMetricSpace D]
    [MeasurableSpace D] {μ : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (μ n)] {X Y : ℕ → Θ → D}
      {W : Measure D} [IsProbabilityMeasure W] {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
        (h : ∀ᵐ θ ∂μ n, dist (X n θ) (Y n θ) ≤ ε) :
    supBL1 μ Y W n ≤ supBL1 μ X W n+ε := by
  have h₁ : μ n {θ | ε < dist (X n θ) (Y n θ)} ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact (measure_mono_null (fun θ hθ => not_le.mpr hθ) (ae_iff.mp h)).le
  refine Real.iSup_le (fun g => ?_) (add_nonneg (supBL1_nonneg n) hε)
  have h₂ := outerExp_sub_outerExp_le g.2 hε le_rfl h₁
  have h₃ :=
      outerExp_sub_outerExp_le (x := Y n) (y := X n) g.2 hε le_rfl
        (by simpa only [dist_comm] using h₁)
  have h₄ := abs_outerExp_sub_le_supBL1 (μ := μ) (X := X) (L := W) g.2 n
  rw [abs_le] at h₄ ⊢
  constructor <;> linarith [h₄.1,h₄.2]

/-- The center can be replaced by a center that is uniformly close. -/
theorem HasLimit.change_center [StandardBorelSpace S] [IsProbabilityMeasure P₀] (hf : MeanEnvelope F f G) {C : T → T → ℝ} {W : Measure (LInf T)} (h : HasLimit s G P₀ F (bridgeProcess s G f) C W) {c : (ℕ → S) → ℕ → T → ℝ} {D : ℕ → (ℕ → S) → ℝ} (hm : ∀ n, Measurable (D n)) (h₀ : ∀ n ω, 0 ≤ D n ω)
    (hD : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), Tendsto (fun n => D n ω) atTop (𝓝 0)) (hc : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), ∀ n : ℕ, 0 < n → ∀ t, √(n : ℝ)*abs (sampleCenter s G (f t) ω n-c ω n t) ≤ D n ω) :
    HasLimit s G P₀ F (fun ω => centeredProcess f (c ω)) C W := by
  have := h.prob
  refine ⟨h.prob,h.tight,h.values,fun ε hε => ?_,fun hF => ?_⟩
  · have h₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), Tendsto (fun n => ENNReal.ofReal (D n ω)) atTop (𝓝 0) := by
      filter_upwards [hD] with ω hω
      have h₂ := ENNReal.tendsto_ofReal hω
      rwa [ENNReal.ofReal_zero] at h₂
    have h₂ :=
        (h.probability (ε/2) (half_pos hε)).add
          (DataPaths.tendsto_exceed (fun n => ENNReal.measurable_ofReal.comp (hm n)) h₁
            (ENNReal.ofReal_pos.mpr (half_pos hε)))
    rw [add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [hc] with ω hω h₃
    by_contra h₄
    obtain ⟨h₅,h₆⟩ := not_or.mp h₄
    have h₇ :=
        supBL1_le_supBL1_add
          (μ := fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω))
            (X := bridgeProcess s G f ω) (Y := centeredProcess f (c ω)) (W := W) (h₀ n ω)
              (ae_dist_bridgeProcess_le hf hn (h₀ n ω) (hω n hn))
    have h₈ : supBL1 (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (bridgeProcess s G f ω) W n ≤ ε/2 := not_lt.mp h₅
    have h₉ : D n ω ≤ ε/2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp (not_lt.mp h₆)
    have h₃' : ε < supBL1 (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (centeredProcess f (c ω)) W n := h₃
    linarith
  · filter_upwards [h.almost hF,hD,hc] with ω h₁ h₂ h₃
    refine h₁.of_distTendstoOuterProb fun ε hε => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0,h₂.eventually (ge_mem_nhds hε)] with n hn h₄
    symm
    refine measure_mono_null (fun P hP => ?_)
        (ae_iff.mp (ae_dist_bridgeProcess_le (s := s) (c := c ω) hf hn (h₀ n ω) (h₃ n hn)))
    exact not_le.mpr (h₄.trans_lt hP)

section Forms
variable [StandardBorelSpace S] [IsProbabilityMeasure P₀]

omit [StandardBorelSpace S] in
/-- The conditions with a square integrable envelope imply the conditions here. -/
theorem MeanPair.of_square (h : DonskerPair s G P₀ F f) : MeanPair s G P₀ F f :=
  ⟨⟨h.envelope.measurable,h.envelope.envelope_measurable,h.envelope.bound,h.envelope.nonneg,h.envelope.square.integrable one_le_two,h.envelope.memLp⟩,h.square.integrable one_le_two,h.envelope.true_memLp h.square,h.point,h.process⟩

/-- **Theorem 1 of the paper** for a mixture of a discrete and an atomless true law. -/
theorem MeanPair.pitmanYor_bernstein_von_mises (h : MeanPair s G P₀ F f) {Pd Pc : Measure S}
    [IsProbabilityMeasure Pd] [IsProbabilityMeasure Pc] {ξ : ℝ} (h₀ : 0 ≤ ξ) (h₁ : ξ ≤ 1)
    (hd : Pd (atoms Pd)ᶜ = 0) (hc : ∀ x, Pc {x} = 0) (hP : P₀ = ENNReal.ofReal (1-ξ) • Pd+ENNReal.ofReal ξ • Pc) (hfd : ∀ t, MemLp (f t) 2 Pd) (hfc : ∀ t, MemLp (f t) 2 Pc) :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (bridgeProcess s G f) (fun t u => (1-ξ)*cov[f t,f u;Pd]+(1-s.discount)*ξ*cov[f t,f u;Pc]+s.discount*(1-s.discount)*ξ*cov[f t,f u;G]
      +s.discount*ξ*(1-s.discount*ξ)*(((1-ξ)*∫ x, f t x ∂Pd+(1-s.discount)*ξ*∫ x, f t x ∂Pc)/(1-s.discount*ξ)-∫ x, f t x ∂G)*(((1-ξ)*∫ x, f u x ∂Pd+(1-s.discount)*ξ*∫ x, f u x ∂Pc)/(1-s.discount*ξ)-∫ x, f u x ∂G)
      +(1-s.discount)*(1-ξ)*ξ/(1-s.discount*ξ)*(∫ x, f t x ∂Pc-∫ x, f t x ∂Pd)*(∫ x, f u x ∂Pc-∫ x, f u x ∂Pd)) W := by
  obtain ⟨W,hW⟩ := h.exists_limit
  exact ⟨W,hW.covariance fun t u => limitCovariance_mixture_eq h₀ h₁ hd hc hP (hfd t) (hfd u)
      (hfc t) (hfc u) (h.envelope.square t) (h.envelope.square u)⟩

/-- The theorem for an atomless true law, with the center of the book. -/
theorem MeanPair.exists_atomless (h : MeanPair s G P₀ F f) (hP : ∀ x, P₀ {x} = 0) :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (fun ω => centeredProcess f (mixedCenter s G f ω)) (fun t u => (1-s.discount)*cov[f t,f u;P₀]+s.discount*(1-s.discount)*cov[f t,f u;G]
      +s.discount*(1-s.discount)*(∫ x, f t x ∂P₀-∫ x, f t x ∂G)*(∫ x, f u x ∂P₀-∫ x, f u x ∂G)) W := by
  obtain ⟨W,hW⟩ := h.exists_limit
  refine ⟨W,
      (hW.covariance fun t u => limitCovariance_atomless_eq hP (h.square t) (h.square u)
        (h.envelope.square t) (h.envelope.square u)).change_center h.envelope (D := fun _ _ => 0)
          (fun _ => measurable_const) (fun _ _ => le_rfl) (ae_of_all _ fun _ => tendsto_const_nhds)
            ?_⟩
  filter_upwards [Exchangeable.ae_measure_singleton_ne_zero P₀] with ω h₃ n hn t
  have hω : Function.Injective ω := fun i j hij => by
    by_contra h₄
    exact h₃ i j h₄ hij (hP _)
  rw [sampleCenter_eq_mixedCenter hω hn,sub_self,abs_zero,mul_zero]

/-- **The first assertion of Corollary 2** for a discrete true law. -/
theorem MeanPair.exists_discrete (h : MeanPair s G P₀ F f) (hP : P₀ (atoms P₀)ᶜ = 0) : ∃ W :
    Measure (LInf T), HasLimit s G P₀ F (bridgeProcess s G f) (fun t u => cov[f t,f u;P₀]) W := by
  obtain ⟨W,hW⟩ := h.exists_limit
  exact ⟨W,hW.covariance fun t u => limitCovariance_eq_covariance hP (h.square t) (h.square u)⟩

/-- The center for a discrete true law can be the empirical measure if powers of the masses are summable. -/
theorem MeanPair.exists_empirical (h : MeanPair s G P₀ F f) {J : Type*} [Countable J] (x : J → S)
    (hx : P₀ (range x)ᶜ = 0) {θ θ' : ℝ} (hθ : 0 ≤ θ) (h₁ : θ < 1/2) (hθ' : 0 ≤ θ') (h₁' : θ' < 1/2)
    (hs : Summable fun j => (P₀.real {x j})^θ) (hs' : Summable fun j => F (x j)*(P₀.real {x j})^θ') :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (fun ω => centeredProcess f (PosteriorArray.sampleMean f ω)) (fun t u => cov[f t,f u;P₀]) W := by
  have hP : P₀ (atoms P₀)ᶜ = 0 := by
    have h₂ : (atoms P₀)ᶜ ⊆ (range x)ᶜ ∪ (range x ∩ (atoms P₀)ᶜ) := fun y hy => by
      by_cases h₃ : y ∈ range x
      · exact Or.inr ⟨h₃,hy⟩
      · exact Or.inl h₃
    refine measure_mono_null h₂ (measure_union_null hx ?_)
    have h₄ : (range x ∩ (atoms P₀)ᶜ).Countable := (countable_range x).mono inter_subset_left
    rw [← biUnion_of_singleton (range x ∩ (atoms P₀)ᶜ)]
    exact (measure_biUnion_null_iff h₄).mpr fun y hy => not_not.mp hy.2
  obtain ⟨W,hW⟩ := h.exists_discrete hP
  refine ⟨W,hW.change_center h.envelope (D := fun n ω => s.discount*(distinctSum (fun _ => (1 : ℝ)) ω n/√n*∫ x, F x ∂G+distinctSum F ω n/√n)) (fun n => ?_) (fun n ω => ?_) ?_ (ae_of_all _ fun ω n hn t => mean_gap_le h.envelope hn t)⟩
  · exact ((((DistinctMeasurable.measurable_distinctSum measurable_const n).div_const _).mul_const _).add ((DistinctMeasurable.measurable_distinctSum h.envelope.envelope_measurable n).div_const _)).const_mul _
  · exact mul_nonneg s.range.1 (add_nonneg (mul_nonneg (div_nonneg (distinctSum_nonneg (fun _ => zero_le_one) n) (Real.sqrt_nonneg _)) (integral_nonneg h.envelope.nonneg)) (div_nonneg (distinctSum_nonneg h.envelope.nonneg n) (Real.sqrt_nonneg _)))
  · filter_upwards
      [DistinctGrowth.ae_tendsto_distinctSum_div_sqrt P₀ x hx (f := fun _ => 1)
        (fun _ => zero_le_one) hθ h₁
          (by simpa using hs),DistinctGrowth.ae_tendsto_distinctSum_div_sqrt P₀ x hx
            h.envelope.nonneg hθ' h₁' hs'] with ω h₄ h₅
    have h₆ := ((h₄.mul_const (∫ x, F x ∂G)).add h₅).const_mul s.discount
    rwa [zero_mul,add_zero,mul_zero] at h₆

/-- **Corollary 2 (i) and (ii)** with polynomial bounds for the masses and for the envelope. -/
theorem MeanPair.pitmanYor_bernstein_von_mises_of_polynomial (h : MeanPair s G P₀ F f) (x : ℕ → S)
    (hx : P₀ (range x)ᶜ = 0) {C D a b : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ j : ℕ, P₀.real {x j} ≤ C*((j : ℝ)+1)^(-a)) (h₂ : ∀ j : ℕ, F (x j) ≤ D*((j : ℝ)+1)^b) (hab : 2*b+2 < a) :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (fun ω => centeredProcess f (PosteriorArray.sampleMean f ω)) (fun t u => cov[f t,f u;P₀]) W := by
  obtain ⟨θ,hθ,hθ₁,hs⟩ :=
      DistinctGrowth.exists_polynomial_summable (f := fun _ => 1) (D := 1) (b := 0)
        (fun j => measureReal_nonneg) (fun _ => zero_le_one) le_rfl h₁ (fun j => by simp)
          (by linarith)
  obtain ⟨θ',hθ',hθ₁',hs'⟩ :=
      DistinctGrowth.exists_polynomial_summable (fun j => measureReal_nonneg)
        (fun j => h.envelope.nonneg (x j)) hb h₁ h₂ hab
  exact h.exists_empirical x hx hθ hθ₁ hθ' hθ₁' (by simpa using hs) hs'

/-- **Corollary 2 (i)** for a bounded class and a regularly varying count of atoms. The proof uses the limit only for `l = 2`. -/
theorem MeanPair.exists_regular (h : MeanPair s G P₀ F f) (hP : P₀ (atoms P₀)ᶜ = 0) {B : ℝ}
    (hB : ∀ x, F x ≤ B) {κ : ℝ} (hκ : κ < 1/2)
    (hr : ∀ l : ℝ, 0 < l → Tendsto (fun u => (RegularGrowth.atomCount P₀ (l*u) : ℝ)/RegularGrowth.atomCount P₀ u) atTop (𝓝 (l^κ))) :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (fun ω => centeredProcess f (PosteriorArray.sampleMean f ω)) (fun t u => cov[f t,f u;P₀]) W := by
  obtain ⟨θ,hθ,hθ₁,hs⟩ := RegularGrowth.exists_regular_summable P₀ hκ (hr 2 (by norm_num))
  have := (countable_atoms P₀).to_subtype
  refine h.exists_empirical (Subtype.val : atoms P₀ → S) (by rwa [Subtype.range_coe]) hθ hθ₁ hθ hθ₁
      hs ?_
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (h.envelope.nonneg _) (Real.rpow_nonneg measureReal_nonneg _)) (fun j => mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg measureReal_nonneg _)) (hs.mul_left B)

end Forms

end NonparametricBayes.MeanPosterior
end

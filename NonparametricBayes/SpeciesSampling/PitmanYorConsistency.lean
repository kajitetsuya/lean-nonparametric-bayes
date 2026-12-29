/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PosteriorSpread
public import NonparametricBayes.SpeciesSampling.DistinctAverages
public import NonparametricBayes.Consistency.ConsistencyModes
public import NonparametricBayes.Posterior.ContinuityBasis
public import NonparametricBayes.Consistency.ConsistencyTransfer
public import NonparametricBayes.Contraction.Coupling
public import NonparametricBayes.Posterior.WeakBorel

/-! # Consistency and inconsistency of the Pitman–Yor posterior
GV (2017), Theorem 14.38, p. 470. The observations are independent with law `P₀`, which can have atoms and a part without atoms. The posterior distribution converges almost surely to `P₀ᵈ+(1-σ)*P₀ᶜ+σ*ξ*G`, where `ξ` is the mass of the part `P₀ᶜ` without atoms. The discount is nonnegative and less than one. For every bounded measurable function, the posterior law of its integral concentrates almost surely at the integral under this limit. The exceptional null set can depend on the function. For the weak topology there is one null set for all neighborhoods. The posterior distribution is consistent if and only if the discount is zero, `P₀` is discrete, or `P₀ᶜ` is a multiple of the center measure. This is proved for consistency almost surely and in probability. If `P₀` is discrete, then `P₀ᶜ = 0` and the last condition holds with the multiple zero. The case is listed separately, as in the book.
The theorems are about the version `speciesPosterior`, which is the law of the random measure
(14.21) by `speciesPosterior_eq_map_posteriorDraw`. By `pitmanYor_posterior`, it is a posterior
distribution if the center measure has no atoms, as the book assumes. If the center measure has
atoms, the theorems still hold for this kernel, but it is in general not a posterior distribution.
The choice of the version matters, because the law of the observations under `P₀` can be singular to
their predictive law. This is so for every discrete `P₀` if the center measure has no atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology Classical
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition
open BridgeLimit (atMeasure measurable_atMeasure)
open DistinctAverages

variable {S : Type*} [MeasurableSpace S] (s : StickParameters)

omit [MeasurableSpace S] in
/-- The sum over the different observations in order of appearance is the sum over the different values. -/
theorem sum_distinct (f : S → ℝ) (ω : ℕ → S) (n : ℕ) : ∑ j, f (distinctValue (prefixSample n ω) j) = distinctSum f ω n := by
  let x := prefixSample n ω
  have hinj : Function.Injective (distinctValue x) := by
    intro j k h
    have hv (j : Fin (distinctCount x)) : ∃ i, x i = distinctValue x j ∧ labels x i = j :=
      ⟨_,rfl,((isPath_blockLabels (Setoid.ker x)).exists_label_eq j.isLt).choose_spec⟩
    obtain ⟨a,ha,ha'⟩ := hv j
    obtain ⟨b,hb,hb'⟩ := hv k
    have h₁ : Setoid.ker x a b := ha.trans (h.trans hb.symm)
    rw [← ker_blockLabels_eq (Setoid.ker x)] at h₁
    exact Fin.ext (ha'.symm.trans (Eq.trans h₁ hb'))
  have himg : Finset.univ.image (distinctValue x) = (Finset.range n).image ω := by
    ext y
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,Fin.isLt _,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,distinctValue_eq x ⟨i,hi⟩⟩
  unfold distinctSum
  rw [← himg,Finset.sum_image fun j _ k _ h => hinj h]

/-- The limit of the posterior distribution in Theorem 14.38. -/
def limitMeasure (P₀ G : Measure S) : Measure S :=
  discretePart P₀+ENNReal.ofReal (1-s.discount) • diffusePart P₀+(ENNReal.ofReal s.discount*diffusePart P₀ univ) • G

variable [MeasurableSingletonClass S]

instance isProbabilityMeasure_limitMeasure (P₀ G : Measure S) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure G] : IsProbabilityMeasure (limitMeasure s P₀ G) := by
  refine ⟨?_⟩
  have h : ENNReal.ofReal (1-s.discount)+ENNReal.ofReal s.discount = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr s.range.2.le) s.range.1,sub_add_cancel,ENNReal.ofReal_one]
  have h₁ := congrArg (fun μ : Measure S => μ univ) (discretePart_add_diffusePart_eq P₀)
  simp only [add_apply,measure_univ] at h₁
  simp only [limitMeasure,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [add_assoc,← add_mul,h,one_mul,h₁]

/-- The limit as a probability measure. -/
def posteriorLimit (P₀ G : Measure S) [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] : ProbabilityMeasure S := ⟨limitMeasure s P₀ G,inferInstance⟩

theorem atMeasure_posteriorLimit_eq (P₀ G : Measure S) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure G] {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, abs (f y) ≤ B) :
    atMeasure f (posteriorLimit s P₀ G) = ∫ y, f y ∂P₀-s.discount*∫ y, f y ∂diffusePart P₀+s.discount*(diffusePart P₀).real univ*∫ y, f y ∂G := by
  have hd : IsFiniteMeasure (discretePart P₀) := inferInstanceAs (IsFiniteMeasure (P₀.restrict _))
  have hc : IsFiniteMeasure (diffusePart P₀) := inferInstanceAs (IsFiniteMeasure (P₀.restrict _))
  have hi (μ : Measure S) [IsFiniteMeasure μ] : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h₁ : ∫ y, f y ∂P₀ = ∫ y, f y ∂discretePart P₀+∫ y, f y ∂diffusePart P₀ := by
    rw [← integral_add_measure (hi _) (hi _),discretePart_add_diffusePart_eq]
  have h₂ : ENNReal.ofReal s.discount*diffusePart P₀ univ ≠ ∞ := by finiteness
  have h₃ : atMeasure f (posteriorLimit s P₀ G) = ∫ y, f y ∂(discretePart P₀+ENNReal.ofReal (1-s.discount) • diffusePart P₀+(ENNReal.ofReal s.discount*diffusePart P₀ univ) • G) := rfl
  rw [h₃,integral_add_measure ((hi _).add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)) ((hi _).smul_measure h₂),
    integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr s.range.2.le),ENNReal.toReal_ofReal s.range.1,h₁]
  simp only [smul_eq_mul,Measure.real]
  ring

/-- The centers of the posterior distribution converge almost surely. -/
theorem ae_tendsto_posteriorCenter [StandardBorelSpace S] (P₀ G : Measure S)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] {f : S → ℝ} (hf : Measurable f) {B : ℝ}
      (hB : ∀ y, abs (f y) ≤ B) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), Tendsto (fun n => posteriorCenter s G f (prefixSample n ω)) atTop (𝓝 (atMeasure f (posteriorLimit s P₀ G))) := by
  have hi : Integrable f P₀ := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  filter_upwards
      [ae_tendsto_average P₀ hf hi,tendsto_distinctSum_limit P₀ hf hB,
        tendsto_distinctSum_limit P₀ (measurable_const (a := (1 : ℝ))) (B := 1) fun _ =>
          (abs_one).le] with ω h₁ h₂ h₃
  rw [integral_const,smul_eq_mul,mul_one] at h₃
  have h₄ : Tendsto (fun n : ℕ => s.concentration/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h₅ := ((h₁.sub (h₂.const_mul s.discount)).add ((h₄.add (h₃.const_mul s.discount)).mul_const (∫ y, f y ∂G))).div (h₄.add_const 1) (by norm_num)
  have h₆ : (∫ y, f y ∂P₀-s.discount*∫ y, f y ∂diffusePart P₀+(0+s.discount*(diffusePart P₀).real univ)*∫ y, f y ∂G)/(0+1) = atMeasure f (posteriorLimit s P₀ G) := by
    rw [atMeasure_posteriorLimit_eq s P₀ G hf hB]
    ring
  rw [h₆] at h₅
  refine h₅.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : s.concentration+n ≠ 0 := by linarith [concentration_pos s]
  have h₇ : (distinctCount (prefixSample n ω) : ℝ) = distinctSum (fun _ => 1) ω n := by
    rw [← sum_distinct]
    simp
  have h₈ : ∑ i, f (prefixSample n ω i) = ∑ i ∈ Finset.range n, f (ω i) := Fin.sum_univ_eq_sum_range (fun i => f (ω i)) n
  unfold posteriorCenter
  rw [sum_distinct,h₇,h₈]
  have h₉ : s.concentration/n+1 = (s.concentration+n)/n := by field_simp
  simp only [Pi.div_apply]
  rw [h₉]
  field_simp

/-- The posterior law of the integral of a bounded measurable function concentrates almost surely at the integral under the limit. -/
theorem ae_tendsto_measure_speciesPosterior_prefixSample [StandardBorelSpace S] (P₀ G : Measure S)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] {f : S → ℝ} (hf : Measurable f) {B : ℝ}
      (hB : ∀ y, abs (f y) ≤ B) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω) {P | ε ≤ abs (atMeasure f P-atMeasure f (posteriorLimit s P₀ G))}) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_posteriorCenter s P₀ G hf hB] with ω h ε hε
  have h₁ : Tendsto (fun n : ℕ => ENNReal.ofReal (10*B^2/(s.concentration+n)/(ε/2)^2)) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun n : ℕ => 10*B^2/(s.concentration+n)/(ε/2)^2) atTop (𝓝 0) := by
      have h₃ := (tendsto_atTop_add_const_left atTop s.concentration (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (10*B^2)
      simpa using h₃.div_const ((ε/2)^2)
    have h₃ := (ENNReal.continuous_ofReal.tendsto 0).comp h₂
    rw [ENNReal.ofReal_zero] at h₃
    exact h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0,(Metric.tendsto_nhds.mp h) (ε/2) (half_pos hε)] with n hn h₂
  refine (measure_mono fun P hP => ?_).trans
      (measure_speciesPosterior_le s G hf hB hn (prefixSample n ω) (half_pos hε))
  rw [Real.dist_eq] at h₂
  have h₃ := abs_sub_le (atMeasure f P) (posteriorCenter s G f (prefixSample n ω)) (atMeasure f (posteriorLimit s P₀ G))
  have h₄ : ε ≤ abs (atMeasure f P-atMeasure f (posteriorLimit s P₀ G)) := hP
  change ε/2 ≤ abs _
  linarith

/-- The posterior distributions as probability measures on the space of probability measures. -/
def posteriorVersion [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G] (n : ℕ) (x : Fin n → S) : ProbabilityMeasure (ProbabilityMeasure S) := ⟨speciesPosterior (pitmanYorWeights s) G n x,inferInstance⟩

variable [TopologicalSpace S] [PseudoMetrizableSpace S] [SecondCountableTopology S] [BorelSpace S]

/-- Theorem 14.38, the limit. The laws `speciesPosterior`, which are the posterior distribution if `G` has no atoms, converge almost surely to the point mass at `P₀ᵈ+(1-σ)*P₀ᶜ+σ*ξ*G` in the weak topology. -/
theorem consistentOnPaths_pitmanYor [StandardBorelSpace S] (P₀ G : Measure S)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] :
    ConsistentOnPaths atTop (Measure.infinitePi fun _ : ℕ => P₀) prefixSample (posteriorVersion s G) (posteriorLimit s P₀ G) := by
  obtain ⟨C,hc,ht,hb⟩ := exists_continuity_basis (limitMeasure s P₀ G)
  have : Countable (↥C) := hc.to_subtype
  let A := fun t : Finset (↥C) => ⋂ i ∈ t, i.val
  have hA (t) : MeasurableSet (A t) := MeasurableSet.biInter t.countable_toSet fun i _ => (ht.isOpen i.property).measurableSet
  have hB (t : Finset (↥C)) (y : S) : abs ((A t).indicator (1 : S → ℝ) y) ≤ 1 := by
    by_cases h : y ∈ A t <;> simp [h]
  have he (t : Finset (↥C)) (P : ProbabilityMeasure S) : atMeasure ((A t).indicator 1) P = (P (A t) : ℝ) := integral_indicator_one (hA t)
  have h :=
      ae_all_iff.mpr fun t => ae_tendsto_measure_speciesPosterior_prefixSample s P₀ G
        (measurable_one.indicator (hA t)) (hB t)
  filter_upwards [h] with ω hω U hU
  obtain ⟨t,V,hV,hu⟩ := exists_mem_nhds_of_countable_tests A
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _; exact ⟨a ∪ b,by ext x; simp [A]; grind⟩) hA
    (by
      intro U hU x hx
      obtain ⟨V,hV,hxV,hVU⟩ := ht.exists_subset_of_mem_open hx hU
      refine ⟨{⟨V,hV⟩},?_⟩
      have he : A {⟨V,hV⟩} = V := by
        ext z
        simp only [A,mem_iInter,Finset.mem_singleton,forall_eq]
      rw [he]
      exact ⟨(ht.isOpen hV).mem_nhds hxV,hVU⟩) hU
  have hε (a : Finset (↥C)) : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ≥0, abs ((r : ℝ)-posteriorLimit s P₀ G (A a)) < ε → r ∈ V a := by
    obtain ⟨ε,hε,h₁⟩ := Metric.mem_nhds_iff.mp (hV a)
    exact ⟨ε,hε,fun r hr => h₁ (by rwa [Metric.mem_ball,NNReal.dist_eq])⟩
  choose ε hε₀ hε₁ using hε
  have h₁ : Tendsto (fun n => ∑ a ∈ t, speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω) {P | ε a ≤ abs (atMeasure ((A a).indicator 1) P-atMeasure ((A a).indicator 1) (posteriorLimit s P₀ G))}) atTop (𝓝 0) := by
    have h₂ := tendsto_finsetSum t fun a _ => hω a (ε a) (hε₀ a)
    simpa using h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun P hP => ?_).trans (measure_biUnion_finset_le t _)
  by_contra h₂
  refine hP (hu P fun a ha => hε₁ a _ ?_)
  by_contra h₃
  refine h₂ (mem_iUnion₂.mpr ⟨a,ha,?_⟩)
  change ε a ≤ abs _
  rw [he,he]
  exact not_lt.mp h₃

omit [TopologicalSpace S] [PseudoMetrizableSpace S] [SecondCountableTopology S] [BorelSpace S] in
/-- The limit is the true distribution exactly in the three cases of Theorem 14.38. -/
theorem posteriorLimit_eq_iff (P₀ G : Measure S) [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] :
    limitMeasure s P₀ G = P₀ ↔ s.discount = 0 ∨ diffusePart P₀ = 0 ∨ diffusePart P₀ = diffusePart P₀ univ • G := by
  have hc : IsFiniteMeasure (diffusePart P₀) := inferInstanceAs (IsFiniteMeasure (P₀.restrict _))
  have hd : IsFiniteMeasure (discretePart P₀) := inferInstanceAs (IsFiniteMeasure (P₀.restrict _))
  have hr (A : Set S) : (limitMeasure s P₀ G A).toReal = (P₀ A).toReal-s.discount*(diffusePart P₀ A).toReal+s.discount*((diffusePart P₀ univ).toReal*(G A).toReal) := by
    have h₁ := congrArg (fun μ : Measure S => (μ A).toReal) (discretePart_add_diffusePart_eq P₀)
    simp only [add_apply] at h₁
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h₁
    simp only [limitMeasure,add_apply,smul_apply,smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr s.range.2.le),ENNReal.toReal_ofReal s.range.1,← h₁]
    ring
  constructor
  · intro h
    by_cases hs : s.discount = 0
    · exact .inl hs
    refine .inr (.inr (Measure.ext fun A _ => ?_))
    have h₁ := hr A
    rw [h] at h₁
    have h₂ : s.discount*((diffusePart P₀ univ).toReal*(G A).toReal-(diffusePart P₀ A).toReal) = 0 := by linarith
    have h₃ := (mul_eq_zero.mp h₂).resolve_left hs
    rw [smul_apply,smul_eq_mul,← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),ENNReal.toReal_mul]
    linarith
  · intro h
    refine Measure.ext fun A _ => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),hr]
    rcases h with h | h | h
    · rw [h]; ring
    · rw [h]; simp
    · have h₁ := congrArg (fun μ : Measure S => (μ A).toReal) h
      simp only [smul_apply,smul_eq_mul,ENNReal.toReal_mul] at h₁
      rw [← h₁]
      ring

/-- Theorem 14.38, consistency in the almost sure sense, for the version `speciesPosterior`. It is consistent at `P₀` if and only if the discount is zero, `P₀` is discrete, or the part of `P₀` without atoms is a multiple of the center measure. -/
theorem pitmanYor_consistent_iff [StandardBorelSpace S] (P₀ G : Measure S) [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] :
    ConsistentOnPaths atTop (Measure.infinitePi fun _ : ℕ => P₀) prefixSample (posteriorVersion s G) (⟨P₀,inferInstance⟩ : ProbabilityMeasure S) ↔
      s.discount = 0 ∨ diffusePart P₀ = 0 ∨ diffusePart P₀ = diffusePart P₀ univ • G := by
  rw [← posteriorLimit_eq_iff s P₀ G]
  have h := consistentOnPaths_pitmanYor s P₀ G
  constructor
  · intro h₁
    by_contra h₂
    have h₃ : posteriorLimit s P₀ G ≠ ⟨P₀,inferInstance⟩ := fun h₄ => h₂ (congrArg Subtype.val h₄)
    obtain ⟨U,V,hU,hV,hUV⟩ := t2_separation_nhds h₃
    obtain ⟨ω,h₄,h₅⟩ := (h.and h₁).exists
    have h₆ := (h₄ U hU).add (h₅ V hV)
    rw [add_zero] at h₆
    refine absurd (ge_of_tendsto' h₆ fun n => ?_) (not_le.mpr zero_lt_one)
    refine le_trans ?_ (measure_union_le _ _)
    rw [← compl_inter,hUV.inter_eq,compl_empty,measure_univ]
  · intro h₁
    have h₂ : posteriorLimit s P₀ G = ⟨P₀,inferInstance⟩ := Subtype.ext h₁
    rwa [h₂] at h

/-- Theorem 14.38, consistency in probability, for the version `speciesPosterior`. The three cases are the same as for almost sure consistency. -/
theorem pitmanYor_consistent_iff_probability [StandardBorelSpace S] (P₀ G : Measure S) [IsProbabilityMeasure P₀] [IsProbabilityMeasure G] :
    ConsistentInProbability atTop (sampleLaw P₀) (posteriorVersion s G) (⟨P₀,inferInstance⟩ : ProbabilityMeasure S) ↔
      s.discount = 0 ∨ diffusePart P₀ = 0 ∨ diffusePart P₀ = diffusePart P₀ univ • G := by
  have : OpensMeasurableSpace (ProbabilityMeasure S) := ⟨weak_borel_le_of_secondCountable⟩
  have hP {θ : ProbabilityMeasure S} (h : ConsistentOnPaths atTop (Measure.infinitePi fun _ : ℕ => P₀) prefixSample (posteriorVersion s G) θ) :
      ConsistentInProbability atTop (sampleLaw P₀) (posteriorVersion s G) θ :=
    path_consistency_implies_probability (R := fun n => speciesPosterior (pitmanYorWeights s) G n)
      (measurePreserving_prefix P₀) h
  refine ⟨fun h₁ => ?_,fun h => hP ((pitmanYor_consistent_iff s P₀ G).mpr h)⟩
  rw [← posteriorLimit_eq_iff s P₀ G]
  have h := hP (consistentOnPaths_pitmanYor s P₀ G)
  by_contra h₂
  have h₃ : posteriorLimit s P₀ G ≠ ⟨P₀,inferInstance⟩ := fun h₄ => h₂ (congrArg Subtype.val h₄)
  obtain ⟨U,V,hU,hV,hUV⟩ := t2_separation_nhds h₃
  have hε : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have h₆ := (h U hU _ hε).add (h₁ V hV _ hε)
  rw [add_zero] at h₆
  refine absurd (ge_of_tendsto' h₆ fun n => ?_) (not_le.mpr zero_lt_one)
  have : IsProbabilityMeasure (sampleLaw P₀ n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  refine le_trans (le_of_eq measure_univ.symm) ((measure_mono fun x _ => ?_).trans (measure_union_le _ _))
  by_contra h₇
  obtain ⟨h₈,h₉⟩ := not_or.mp h₇
  have h₀ : (posteriorVersion s G n x : Measure (ProbabilityMeasure S)) Uᶜ+(posteriorVersion s G n x : Measure (ProbabilityMeasure S)) Vᶜ < 2⁻¹+2⁻¹ := ENNReal.add_lt_add (not_le.mp h₈) (not_le.mp h₉)
  rw [ENNReal.inv_two_add_inv_two] at h₀
  refine absurd ((measure_union_le _ _).trans_lt h₀) (not_lt.mpr ?_)
  rw [← compl_inter,hUV.inter_eq,compl_empty,measure_univ]

end NonparametricBayes.SpeciesSampling

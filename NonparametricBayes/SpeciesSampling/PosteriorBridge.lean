/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorProcess

/-! # The Bernstein–von Mises theorem for finitely many functions
GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1, PDF pp. 5–6, for finite classes of functions. The functions are square integrable under the true law and under the center measure. The limit holds for almost every data sequence. The center is the average over the observations, plus `σ*K/n` times the difference of the center measure and the average over the different observations, as in the paper.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages EmpiricalProcess.CubeRoot
open BridgeLimit (atMeasure)

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S}

section Paths
variable [StandardBorelSpace S] (P₀ : Measure S) [IsProbabilityMeasure P₀]

theorem ae_tendsto_pointAverage (s : StickParameters) {g : S → ℝ} (hg : Measurable g)
    (hi : Integrable g P₀) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      Tendsto (pointAverage s ω g) atTop (𝓝 (pointMean s P₀ g)) := by
  filter_upwards [ae_tendsto_average P₀ hg hi,tendsto_distinctSum_integrable P₀ hg hi] with ω h₁ h₂
  refine (h₁.sub (h₂.const_mul s.discount)).congr fun n => ?_
  unfold pointAverage
  ring

variable {T : Type*} {f : T → S → ℝ} {F : S → ℝ}

omit hG in
/-- Almost every data sequence is good for countably many functions. -/
theorem goodPath_ae [Countable T] (s : StickParameters) (hf : Envelope F f G) (hF : MemLp F 2 P₀) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), GoodPath s F f P₀ ω ((diffusePart P₀).real univ) := by
  have hm (t : T) : MemLp (f t) 2 P₀ := hF.of_le (hf.measurable t).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (hf.bound t x).trans (le_abs_self _))
  have h₁ :=
      tendsto_distinctSum_integrable P₀ (measurable_const (a := (1 : ℝ))) (integrable_const _)
  have h₂ :=
      ae_all_iff.mpr fun t => ae_tendsto_pointAverage P₀ s (hf.measurable t)
        ((hm t).integrable one_le_two)
  have h₃ :=
      ae_all_iff.mpr fun t => ae_all_iff.mpr fun u => ae_tendsto_pointAverage P₀ s
        ((hf.measurable t).mul (hf.measurable u)) ((hm t).integrable_mul (hm u))
  have h₄ := ae_all_iff.mpr fun R :
      ℕ => ae_tendsto_pointAverage P₀ s (g := fun x => excess R (F x))
        (((measurable_id.pow_const 2).indicator measurableSet_Ioi).comp hf.envelope_measurable)
          (GammaMoments.integrable_tail hF R)
  filter_upwards [h₁,h₂,h₃,h₄] with ω h₅ h₆ h₇ h₈
  refine ⟨hF,?_,h₆,h₇,h₈⟩
  rwa [integral_const,smul_eq_mul,mul_one] at h₅

end Paths

/-- The center of the paper. -/
def sampleCenter (s : StickParameters) (G : Measure S) (g : S → ℝ) (ω : ℕ → S) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, g (ω i))/n+s.discount*(distinctCount (prefixSample n ω)/n)*(∫ x, g x ∂G-distinctSum g ω n/distinctCount (prefixSample n ω))

omit hG in
theorem sampleCenter_eq (g : S → ℝ) {n : ℕ} (hn : 0 < n) : sampleCenter s G g ω n = pointAverage s ω g n+s.discount*(distinctCount (prefixSample n ω)/n)*∫ x, g x ∂G := by
  have h₁ : (distinctCount (prefixSample n ω) : ℝ) ≠ 0 := by exact_mod_cast (distinctCount_pos hn (prefixSample n ω)).ne'
  have h₂ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sampleCenter pointAverage
  field_simp
  ring

omit hG in
theorem posteriorCenter_sub_sampleCenter_eq_concentration (g : S → ℝ) {n : ℕ} (hn : 0 < n) :
    posteriorCenter s G g (prefixSample n ω)-sampleCenter s G g ω n =
      s.concentration*(∫ x, g x ∂G-sampleCenter s G g ω n)/(s.concentration+n) := by
  have h₁ : s.concentration+(n : ℝ) ≠ 0 := (total_pos s hn).ne'
  have h₂ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₃ : ∑ i : Fin n, g (prefixSample n ω i) = ∑ i ∈ Finset.range n, g (ω i) := (Finset.sum_range fun i => g (ω i)).symm
  rw [sampleCenter_eq g hn]
  unfold posteriorCenter pointAverage
  rw [sum_distinct,h₃]
  field_simp
  ring

omit [MeasurableSpace S] in
theorem abs_pointAverage_le {g h : S → ℝ} (hg : ∀ x, abs (g x) ≤ h x) (n : ℕ) : abs (pointAverage s ω g n) ≤ pointAverage s ω h n := by
  rw [← sum_points,← sum_points,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (Nat.cast_nonneg n)
  rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hg _) (NNReal.coe_nonneg _)

variable {T : Type*} {f : T → S → ℝ} {F : S → ℝ}

/-- The centers are bounded along a good data sequence, uniformly over the class. -/
theorem GoodPath.exists_center {P₀ : Measure S} {ξ : ℝ} (hf : Envelope F f G)
    (h : GoodPath s F f P₀ ω ξ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t,
      abs (∫ x, f t x ∂G-sampleCenter s G (f t) ω n) ≤ C := by
  let c := ∫ x, F x ∂G
  have hc : 0 ≤ c := integral_nonneg hf.nonneg
  have hs := s.range
  have h₁ : Tendsto (fun n : ℕ => 1-s.discount*(distinctSum (fun _ => (1 : ℝ)) ω n/n)) atTop (𝓝 (1-s.discount*ξ)) := (h.count.const_mul _).const_sub 1
  have h₂ := (h₁.add (h.tail 0)).add ((h.count.const_mul s.discount).mul_const c)
  have h₃ := h₂.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨c+max (1-s.discount*ξ+pointMean s P₀ (fun x => excess ((0 : ℕ) : ℝ) (F x))+s.discount*ξ*c+1) 0,add_nonneg hc (le_max_right _ _),?_⟩
  filter_upwards [h₃,eventually_gt_atTop 0] with n h₄ hn t
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₅ : abs (∫ x, f t x ∂G) ≤ c := norm_integral_le_of_norm_le (f := f t) (hf.square.integrable one_le_two) (ae_of_all _ (hf.bound t))
  have hK : distinctSum (fun _ => (1 : ℝ)) ω n = distinctCount (prefixSample n ω) := by
    rw [← sum_distinct]
    simp
  have h₆ (x : S) : abs (f t x) ≤ 1+excess ((0 : ℕ) : ℝ) (F x) := by
    refine (hf.bound t x).trans ?_
    unfold excess
    by_cases hx : ((0 : ℕ) : ℝ) < F x
    · rw [indicator_of_mem (s := {x : ℝ | ((0 : ℕ) : ℝ) < x}) hx]
      nlinarith [sq_nonneg (F x-1)]
    · rw [indicator_of_notMem (s := {x : ℝ | ((0 : ℕ) : ℝ) < x}) hx]
      push_cast at hx
      linarith
  have h₇ := abs_pointAverage_le (s := s) (ω := ω) h₆ n
  have h₈ : pointAverage s ω (fun x => 1+excess ((0 : ℕ) : ℝ) (F x)) n = 1-s.discount*(distinctSum (fun _ => (1 : ℝ)) ω n/n)+pointAverage s ω (fun x => excess ((0 : ℕ) : ℝ) (F x)) n := by
    unfold pointAverage distinctSum
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    field_simp
    ring
  rw [h₈] at h₇
  have h₉ : abs (sampleCenter s G (f t) ω n) ≤ max (1-s.discount*ξ+pointMean s P₀ (fun x => excess ((0 : ℕ) : ℝ) (F x))+s.discount*ξ*c+1) 0 := by
    rw [sampleCenter_eq _ hn]
    refine (abs_add_le _ _).trans (le_trans ?_ (h₄.le.trans (le_max_left _ _)))
    refine add_le_add h₇ ?_
    rw [abs_mul,hK]
    have h₀ : 0 ≤ s.discount*((distinctCount (prefixSample n ω) : ℝ)/n) := mul_nonneg hs.1 (by positivity)
    rw [abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left h₅ h₀
  exact (abs_sub _ _).trans (add_le_add h₅ h₉)

/-- The scaled integrals of the class, centered as in the paper. -/
def bridgeProcess (s : StickParameters) (G : Measure S) (f : T → S → ℝ) (ω : ℕ → S) (n : ℕ) (P : ProbabilityMeasure S) : LInf T :=
  toLInf fun t => √(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)

theorem toLInf_dist_le {g h : T → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh : BddAbove (range fun t => ‖h t‖)) (hgh : ∀ t, abs (g t-h t) ≤ C) : dist (toLInf g) (toLInf h) ≤ C := by
  have hg : BddAbove (range fun t => ‖g t‖) := by
    obtain ⟨B,hB⟩ := hh
    refine ⟨C+B,?_⟩
    rintro _ ⟨t,rfl⟩
    have h₁ : ‖h t‖ ≤ B := hB ⟨t,rfl⟩
    have h₂ := norm_add_le (g t-h t) (h t)
    rw [sub_add_cancel] at h₂
    exact h₂.trans (add_le_add (hgh t) h₁)
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hC fun t => ?_
  rw [FunLike.coe_sub,Pi.sub_apply,toLInf_apply hg,toLInf_apply hh]
  exact hgh t

theorem ae_integrable_posterior_regular [MeasurableEq S] (hf : Envelope F f G) {n : ℕ} (hn : 0 < n)
    : ∀ᵐ P : ProbabilityMeasure S ∂speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω),
      Integrable F (P : Measure S) := by
  have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,hn⟩⟩
  rw [← map_assemble_eq_speciesPosterior_prefixSample s G ω hn,
      ae_map_iff (measurable_assemble G ω n).aemeasurable
        (measurableSet_integrable hf.envelope_measurable)]
  have hs : 0 < ∑ i, (shapes s ω n i : ℝ) := by
    have h := cellShape_sum s hn (prefixSample n ω)
    rw [NNReal.coe_sum] at h
    rw [show ∑ i, (shapes s ω n i : ℝ) = s.concentration+n from (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h]
    exact total_pos s hn
  filter_upwards
      [ae_fst_nonneg_and_integrable_snd (s := s) (ω := ω) hf n,total_positive (ρ := laws s G ω) hs]
        with x hx h₁
  have h₂ : ∑ j : Fin n ⊕ Fin (distinctCount (prefixSample n ω)), (x (finSumFinEquiv j)).1 = ∑ i, (x i).1 := Equiv.sum_comp finSumFinEquiv fun i => (x i).1
  let w := proportions fun i : Fin n ⊕ Fin (distinctCount (prefixSample n ω)) => (x (finSumFinEquiv i)).1
  have hw (i) : 0 ≤ w i := div_nonneg (hx _).1 (h₂ ▸ h₁.le)
  have hw₁ : ∑ i, w i = 1 := by
    unfold w proportions
    rw [← Finset.sum_div]
    exact div_self (h₂ ▸ h₁.ne')
  rw [assemble_eq G ω hn x,RandomMixture.mixture_coe hw hw₁]
  exact integrable_finsetSum_measure.mpr fun i _ => (hx _).2.smul_measure ENNReal.ofReal_ne_top

/-- The center can be replaced by the center of the paper. -/
theorem GoodPath.weakConv_recenter [MeasurableEq S] {P₀ : Measure S} {ξ : ℝ} (hf : Envelope F f G)
    (h : GoodPath s F f P₀ ω ξ) {W : Measure (LInf T)} [IsProbabilityMeasure W]
    (hW : WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (posteriorProcess s G F f ω) atTop W) :
    WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (bridgeProcess s G f ω) atTop W := by
  obtain ⟨C,hC,h₁⟩ := h.exists_center hf
  refine hW.of_distTendstoOuterProb fun ε hε => ?_
  refine tendsto_const_nhds.congr' ?_
  have h₂ : Tendsto (fun n : ℕ => √(n : ℝ)*(abs s.concentration*C/(s.concentration+n))) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun n : ℕ => abs s.concentration*C*(√(n : ℝ))⁻¹*(s.concentration/(n : ℝ)+1)⁻¹) atTop (𝓝 (abs s.concentration*C*0*(0+1)⁻¹)) := by
      refine (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul _).mul (Tendsto.inv₀ ((tendsto_const_div_atTop_nhds_zero_nat _).add_const 1) (by norm_num))
    rw [mul_zero,zero_mul] at h₃
    refine h₃.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₄ : s.concentration+(n : ℝ) ≠ 0 := (total_pos s hn).ne'
    have h₅ : s.concentration/(n : ℝ)+1 = (s.concentration+n)/n := by rw [add_div,div_self hn'.ne']
    have h₆ : √(n : ℝ)^2 = n := Real.sq_sqrt hn'.le
    have h₇ : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    rw [h₅,inv_div]
    field_simp
    rw [h₆]
  filter_upwards [eventually_gt_atTop 0,h₁,h₂.eventually (gt_mem_nhds hε)] with n hn h₃ h₄
  symm
  refine measure_mono_null (fun P hP => ?_)
      (ae_iff.mp (ae_integrable_posterior_regular (s := s) (ω := ω) hf hn))
  intro hi
  have h₅ : ε < dist (posteriorProcess s G F f ω n P) (bridgeProcess s G f ω n P) := hP
  have hN : 0 < s.concentration+(n : ℝ) := total_pos s hn
  refine h₅.not_ge (le_trans ?_ h₄.le)
  refine toLInf_dist_le (by positivity) ?_ fun t => ?_
  · refine ⟨√(n : ℝ)*(∫ x, F x ∂(P : Measure S)+(C+∫ x, F x ∂G)),?_⟩
    rintro _ ⟨t,rfl⟩
    change ‖√(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h₆ : abs (atMeasure (f t) P) ≤ ∫ x, F x ∂(P : Measure S) := norm_integral_le_of_norm_le (f := f t) hi (ae_of_all _ (hf.bound t))
    have h₇ : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.square.integrable one_le_two) (ae_of_all _ (hf.bound t))
    have h₈ := h₃ t
    rw [abs_le] at h₆ h₇ h₈ ⊢
    constructor <;> linarith [h₆.1,h₆.2,h₇.1,h₇.2,h₈.1,h₈.2]
  · rw [cutMean_eq_atMeasure hi,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [show atMeasure (f t) P-posteriorCenter s G (f t) (prefixSample n ω)-(atMeasure (f t) P-sampleCenter s G (f t) ω n) = -(posteriorCenter s G (f t) (prefixSample n ω)-sampleCenter s G (f t) ω n) by ring,
      abs_neg,posteriorCenter_sub_sampleCenter_eq_concentration _ hn,abs_div,abs_mul,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₃ t) (abs_nonneg _)) hN.le

/-- The Bernstein–von Mises theorem for finitely many functions, for almost every data sequence. -/
theorem finite_bernstein_vonMises [StandardBorelSpace S] [Nonempty T] [Finite T] (P₀ : Measure S) [IsProbabilityMeasure P₀] (s : StickParameters) (hf : Envelope F f G) (hF : MemLp F 2 P₀) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => limitCovariance s G P₀ ((diffusePart P₀).real univ) (f (c j)) (f (c l)))) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (bridgeProcess s G f ω) atTop W := by
  have h₁ := goodPath_ae P₀ s hf hF
  obtain ⟨ω₀,h₀⟩ := h₁.exists
  obtain ⟨W,hW,hK,hm,-⟩ := h₀.exists_finite_limit hf
  refine ⟨W,hW,hK,hm,h₁.mono fun ω h => ?_⟩
  obtain ⟨W',hW',hK',hm',hc⟩ := h.exists_finite_limit hf
  have h₂ : W' = W := measure_eq_of_map_coordVec_eq_of_isTight hK' hK fun k c => (hm' k c).trans (hm k c).symm
  rw [h₂] at hc
  exact h.weakConv_recenter hf hc

end NonparametricBayes.PosteriorArray
end

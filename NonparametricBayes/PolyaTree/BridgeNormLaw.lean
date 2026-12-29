/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BridgeNorm
public import NonparametricBayes.PolyaTree.CredibleCoverage

/-! # Uniform distances between distribution functions of norms
Castillo and Mismer, arXiv:1911.12106v2, Theorem 4, p. 15 of the PDF, and its proof, p. 24. The weighted norm of the Gaussian bridge has no atoms, because the supremum is attained and every Haar coefficient has a positive variance. By compactness its distribution function has a uniform modulus over the class. The distribution functions of the sampling error and of the posterior are then uniformly close to it. The compactness argument replaces a citation in the source.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open FractionalPosterior

attribute [local instance] isProbabilityMeasure_normalRows

/-- The Haar coefficients of the bridge have no atoms when the cells have positive mass. -/
theorem measure_normalRows_eq_zero {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hP : ∀ l, 0 < binaryMass P l) (l : List Bool) (x : ℝ) :
    normalRows (List Bool) {z | bridgeHaar P z l = x} = 0 := by
  let k := l.length
  let w := fun j : List Bool => if j = false::l then (√2)^k else if j = true::l then -(√2)^k else 0
  have hs : 0 < (√2)^k := by positivity
  have hw (q : List Bool → ℝ) : ∑ j ∈ binaryLevel (k+1), w j*q j = haarMass q l := by
    rw [sum_binaryLevel_succ,Finset.sum_eq_single_of_mem l (mem_binaryLevel_iff_length_eq.mpr rfl)]
    · simp [w,haarMass,k]
      ring
    · intro j _ hj
      simp [w,hj]
  have hv : 0 < levelVariance P (k+1) w := by
    have e₁ : ∑ j ∈ binaryLevel (k+1), binaryMass P j*w j^2 = ((√2)^k)^2*(binaryMass P (false::l)+binaryMass P (true::l)) := by
      rw [sum_binaryLevel_succ,
          Finset.sum_eq_single_of_mem l (mem_binaryLevel_iff_length_eq.mpr rfl)]
      · simp [w]
        ring
      · intro j _ hj
        simp [w,hj]
    have e₂ : ∑ j ∈ binaryLevel (k+1), binaryMass P j*w j = (√2)^k*(binaryMass P (false::l)-binaryMass P (true::l)) := by
      simp_rw [mul_comm (binaryMass P _)]
      exact hw _
    rw [levelVariance,e₁,e₂,mul_pow,← mul_sub]
    refine mul_pos (by positivity) ?_
    have h₁ := hP (false::l)
    have h₂ := hP (true::l)
    have h₃ : binaryMass P (false::l)+binaryMass P (true::l) ≤ 1 := by
      rw [binaryMass_add]
      exact measureReal_le_one
    nlinarith [mul_pos h₁ h₂]
  have hm : Measurable fun z => bridgeHaar P z l := measurable_bridgeHaar P l
  have he : (normalRows (List Bool)).map (fun z => bridgeHaar P z l) = gaussianReal 0 (levelVariance P (k+1) w).toNNReal := by
    have : IsProbabilityMeasure ((normalRows (List Bool)).map fun z => bridgeHaar P z l) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h₁ := bridge_contrasts_charFun_eq P (k+1) w t
    simp_rw [hw] at h₁
    change charFun ((normalRows (List Bool)).map fun z => haarMass (bridgeMass P z) l) t = _
    rw [h₁,charFun_gaussianReal]
    congr 1
    have h₂ : (((levelVariance P (k+1) w).toNNReal:ℝ):ℂ) = (levelVariance P (k+1) w:ℂ) := by rw [coe_toNNReal _ hv.le]
    rw [← h₂]
    push_cast
    ring
  change normalRows (List Bool) ((fun z => bridgeHaar P z l) ⁻¹' {x}) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton x),he]
  exact gaussianReal_absolutelyContinuous 0 (toNNReal_pos.mpr hv).ne' (measure_singleton x)

variable {v : ℕ → ℝ} {α c C : ℝ} {L : ℕ → ℕ}

theorem BridgeGaps.ae_weightedNull_bridgeHaar (hv : ∀ k, 0 < v k) (hB : BridgeGaps v α c C)
    {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hP : RegularPathTruth P α c C) :
    ∀ᵐ z ∂normalRows (List Bool), WeightedNull (fun l : List Bool => v l.length) (bridgeHaar P z) := by
  have h₁ (k : ℕ) : ∀ᵐ z ∂normalRows (List Bool), ∃ N : ℕ, ∀ l : List Bool, N ≤ l.length → |bridgeHaar P z l| ≤ 1/(k+1:ℝ)*v l.length := by
    refine le_antisymm (le_of_forall_gt fun x hx => ?_) zero_le
    obtain ⟨δ,hδ,hδ₁⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < x := by
      obtain ⟨q,hq,hq₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
      exact ⟨q,by exact_mod_cast hq,by rwa [ENNReal.ofReal_coe_nnreal]⟩
    obtain ⟨N,hN⟩ := hB (min δ (1/(k+1:ℝ))) (lt_min hδ (by positivity))
    refine lt_of_le_of_lt ((measure_fail_mono (Eventually.of_forall fun s hc => ⟨N,fun l hl => (hc l hl).trans ?_⟩)).trans
      ((hN P hP).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))) hδ₁
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hv _).le
  filter_upwards [ae_all_iff.mpr h₁] with s hs
  exact weightedNull_null_of_deep (fun l => hv _) hs

/-- The norm of a weighted null sequence is attained unless it is zero. -/
theorem exists_abs_eq_weightedNorm_mul {r x : List Bool → ℝ} (hr : ∀ l, 0 < r l)
    (hx : WeightedNull r x) :
    ∃ l, |x l| = weightedNorm r x*r l := by
  have hb := hx.bddAbove_range_abs_div hr
  by_cases h₀ : ∀ l, x l = 0
  · refine ⟨[],?_⟩
    have h : weightedNorm r x = 0 := by simp [weightedNorm,h₀]
    rw [h,h₀,abs_zero,zero_mul]
  · push Not at h₀
    obtain ⟨j,hj⟩ := h₀
    let ε := |x j|/r j
    have hε : 0 < ε := div_pos (abs_pos.mpr hj) (hr j)
    have hf : {l | ¬dist (x l/r l) 0 < ε}.Finite := Metric.tendsto_nhds.mp hx ε hε
    have hj' : j ∈ hf.toFinset := by
      rw [Set.Finite.mem_toFinset]
      change ¬dist (x j/r j) 0 < ε
      rw [dist_zero_right,norm_eq_abs,abs_div,abs_of_pos (hr j)]
      exact lt_irrefl _
    obtain ⟨m,hm,hm₁⟩ := hf.toFinset.exists_max_image (fun l => |x l|/r l) ⟨j,hj'⟩
    refine ⟨m,?_⟩
    have h : weightedNorm r x = |x m|/r m := by
      refine le_antisymm (ciSup_le fun l => ?_) (le_ciSup hb m)
      by_cases hl : l ∈ hf.toFinset
      · exact hm₁ l hl
      · rw [Set.Finite.mem_toFinset] at hl
        have h₁ : dist (x l/r l) 0 < ε := not_not.mp hl
        rw [dist_zero_right,norm_eq_abs,abs_div,abs_of_pos (hr l)] at h₁
        exact h₁.le.trans (hm₁ j hj')
    rw [h,div_mul_cancel₀ _ (hr m).ne']

/-- The norm of the bridge has no atoms. -/
theorem measure_law_singleton_eq_zero (hv : ∀ k, 0 < v k) (hc : 0 < c) (hB : BridgeGaps v α c C)
    {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hP : RegularPathTruth P α c C) (ρ : ℝ) :
    (law (normalRows (List Bool)) (measurable_bridgeNorm (v := v) P) : Measure ℝ) {ρ} = 0 := by
  have hp (l : List Bool) : 0 < binaryMass P l := pos_of_mul_pos_left (hc.trans_le (hP l).1.1) (by positivity)
  have hr (l : List Bool) : 0 < (fun l : List Bool => v l.length) l := hv _
  change (normalRows (List Bool)).map _ {ρ} = 0
  rw [Measure.map_apply (measurable_bridgeNorm P) (measurableSet_singleton ρ)]
  have h₁ : normalRows (List Bool) (⋃ l : List Bool, {z | bridgeHaar P z l = ρ*v l.length} ∪ {z | bridgeHaar P z l = -(ρ*v l.length)}) = 0 :=
    measure_iUnion_null fun l => measure_union_null (measure_normalRows_eq_zero hp l _)
      (measure_normalRows_eq_zero hp l _)
  refine measure_mono_null_ae ?_ h₁
  filter_upwards [hB.ae_weightedNull_bridgeHaar hv hP] with z hz hz₁
  have hz₂ : weightedNorm (fun l : List Bool => v l.length) (bridgeHaar P z) = ρ := hz₁
  obtain ⟨l,hl⟩ := exists_abs_eq_weightedNorm_mul hr hz
  rw [hz₂] at hl
  refine mem_iUnion.mpr ⟨l,?_⟩
  rcases abs_choice (bridgeHaar P z l) with h | h
  · exact Or.inl (h.symm.trans hl)
  · exact Or.inr (by change bridgeHaar P z l = _; rw [h] at hl; linarith)

/-- The distribution function of the norm of the bridge. -/
def bridgeCDF (v : ℕ → ℝ) (P : Measure (ℕ → Bool)) (ρ : ℝ) : ℝ :=
  (normalRows (List Bool)).real {z | weightedNorm (fun l : List Bool => v l.length) (bridgeHaar P z) ≤ ρ}

theorem cdf_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (x : ℝ) :
    cdf (law P hf : Measure ℝ) x = P.real {ω | f ω ≤ x} := by
  rw [cdf_eq_real]
  exact map_measureReal_apply hf measurableSet_Iic

/-- The distribution function of the bridge norm has a uniform modulus over the class. -/
theorem exists_bridge_modulus (hv : ∀ k, 0 < v k) (hc : 0 < c) (hB : BridgeGaps v α c C) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
      ∀ ρ, bridgeCDF v P (ρ+δ) ≤ bridgeCDF v P ρ+η := by
  by_contra hn
  push Not at hn
  have hd (k : ℕ) : (0:ℝ) < 1/(k+1:ℝ) := by positivity
  have hd₁ (k : ℕ) : 1/(k+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [k.cast_nonneg (α := ℝ)])
  choose P hP hP₁ ρ hρ using fun k : ℕ => hn (1/(k+1:ℝ)) (hd k) (hd₁ k)
  obtain ⟨Q,hQ,hQ₁,φ,hφ,hl⟩ := exists_class_compact hc hP hP₁
  have hi (n : ℕ) : IsProbabilityMeasure (P (φ n)) := hP _
  have h₁ := tendsto_bridge_norm (P := fun n => P (φ n)) hv hc hB (fun n => hP₁ _) hQ₁ hl
  have hm := measurable_bridgeNorm (v := v)
  have hs (n : ℕ) : Measurable fun z => weightedNorm (fun l : List Bool => v l.length) (bridgeHaar (P (φ n)) z)-1/((φ n:ℕ)+1:ℝ) :=
    (hm _).sub_const _
  have h₀ (ε : ℝ) (hε : 0 < ε) : normalRows (List Bool) {z | ε < |weightedNorm (fun l : List Bool => v l.length) (bridgeHaar Q z)-
      weightedNorm (fun l : List Bool => v l.length) (bridgeHaar Q z)|} ≤ ENNReal.ofReal ε := by
    refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun z hz => ?_) measure_empty) zero_le
    change ε < |_| at hz
    rw [sub_self,abs_zero] at hz
    exact lt_asymm hε hz
  have h₂ : Tendsto (fun n => law (normalRows (List Bool)) (hs n)) atTop (𝓝 (law (normalRows (List Bool)) (hm Q))) := by
    refine tendsto_weak_approximation (S := fun _ => normalRows (List Bool)) hs (hm Q) fun ε hε =>
      ⟨fun n z => weightedNorm (fun l : List Bool => v l.length) (bridgeHaar (P (φ n)) z),fun n => hm _,_,hm Q,h₁,?_,h₀ ε hε⟩
    have h₃ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [h₃.eventually (gt_mem_nhds hε)] with n hn
    have he : {z | ε < |weightedNorm (fun l : List Bool => v l.length) (bridgeHaar (P (φ n)) z)-1/((φ n:ℕ)+1:ℝ)-
        weightedNorm (fun l : List Bool => v l.length) (bridgeHaar (P (φ n)) z)|} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      change ε < |_| at hz
      rw [sub_sub_cancel_left,abs_neg,abs_of_pos (hd _)] at hz
      exact lt_asymm hz hn
    rw [he,measure_empty]
    exact zero_le
  have hq := measure_law_singleton_eq_zero hv hc hB hQ₁
  obtain ⟨n,h₃,h₄⟩ :=
      ((eventually_abs_cdf_le h₁ hq (ε := η/4) (by positivity)).and
        (eventually_abs_cdf_le h₂ hq (ε := η/4) (by positivity))).exists
  have h₅ := h₃ (ρ (φ n))
  have h₆ := h₄ (ρ (φ n))
  rw [cdf_law_eq,cdf_law_eq] at h₅ h₆
  have h₇ : (normalRows (List Bool)).real {z | weightedNorm (fun l : List Bool => v l.length) (bridgeHaar (P (φ n)) z)-1/((φ n:ℕ)+1:ℝ) ≤
      ρ (φ n)} = bridgeCDF v (P (φ n)) (ρ (φ n)+1/((φ n:ℕ)+1:ℝ)) := by
    refine congrArg _ (Set.ext fun z => ?_)
    exact sub_le_iff_le_add
  rw [h₇] at h₆
  have h₈ := hρ (φ n)
  change _ < bridgeCDF v (P (φ n)) _ at h₈
  change |bridgeCDF v (P (φ n)) (ρ (φ n))-_| ≤ _ at h₅
  linarith [abs_le.mp h₅,abs_le.mp h₆,(abs_le.mp h₅).1,(abs_le.mp h₆).2]

/-- The distribution function of the norm of the sampling error is uniformly close to that of the bridge. -/
theorem eventually_sample_uniform_le (hv : ∀ k, 0 < v k) (hc : 0 < c) (hB : BridgeGaps v α c C)
    (hS : SampleGaps v L α c C)
    (hL : Tendsto L atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C → ∀ ρ,
      |(sampleLaw P n).real {y | weightedNorm (fun l : List Bool => v l.length) (sampleHaar P y (L n)) ≤ ρ}-bridgeCDF v P ρ| ≤ η := by
  by_contra hn
  have hn := not_eventually.mp hn
  obtain ⟨ψ,hψ,hψ₁⟩ := extraction_of_frequently_atTop hn
  push Not at hψ₁
  choose P hP hP₁ ρ hρ using hψ₁
  obtain ⟨Q,hQ,hQ₁,φ,hφ,hl⟩ := exists_class_compact hc hP hP₁
  have hi (n : ℕ) : IsProbabilityMeasure (P (φ n)) := hP _
  have h₁ := tendsto_bridge_norm (P := fun n => P (φ n)) hv hc hB (fun n => hP₁ _) hQ₁ hl
  let θ := fun j => ψ (φ j)
  have hθ : StrictMono θ := hψ.comp hφ
  let R := Function.extend θ (fun j => P (φ j)) fun _ => Q
  have hR (n : ℕ) : R (θ n) = P (φ n) := hθ.injective.extend_apply _ _ _
  have hR₁ (n : ℕ) : IsProbabilityMeasure (R n) ∧ RegularPathTruth (R n) α c C := by
    by_cases h : ∃ j, θ j = n
    · obtain ⟨j,rfl⟩ := h
      rw [hR]
      exact ⟨hP _,hP₁ _⟩
    · have he : R n = Q := Function.extend_apply' _ _ _ h
      rw [he]
      exact ⟨hQ,hQ₁⟩
  have hR₂ (n : ℕ) : IsProbabilityMeasure (R n) := (hR₁ n).1
  have hR₃ (l : List Bool) : Tendsto (fun n => binaryMass (R n) l) atTop (𝓝 (binaryMass Q l)) := by
    refine (extend_limit hθ (hl l) (g := fun _ => binaryMass Q l) tendsto_const_nhds).congr fun n => ?_
    by_cases h : ∃ j, θ j = n
    · obtain ⟨j,rfl⟩ := h
      rw [hθ.injective.extend_apply,hR]
    · have he : R n = Q := Function.extend_apply' _ _ _ h
      rw [Function.extend_apply' _ _ _ h,he]
  have h₂ := tendsto_sample_norm hv hB hS hL (fun n => (hR₁ n).2) hQ₁ hR₃
  have hq := measure_law_singleton_eq_zero hv hc hB hQ₁
  obtain ⟨n,h₃,h₄⟩ := ((eventually_abs_cdf_le h₁ hq (ε := η/4) (by positivity)).and
    (hθ.tendsto_atTop.eventually (eventually_abs_cdf_le h₂ hq (ε := η/4) (by positivity)))).exists
  have h₅ := h₃ (ρ (φ n))
  have h₆ := h₄ (ρ (φ n))
  rw [cdf_law_eq,cdf_law_eq] at h₅ h₆
  have h₇ : (sampleLaw (R (θ n)) (θ n)).real {y | weightedNorm (fun l : List Bool => v l.length) (sampleHaar (R (θ n)) y (L (θ n))) ≤ ρ (φ n)} =
      (sampleLaw (P (φ n)) (θ n)).real {y | weightedNorm (fun l : List Bool => v l.length) (sampleHaar (P (φ n)) y (L (θ n))) ≤ ρ (φ n)} := by
    rw [hR]
  rw [h₇] at h₆
  have h₈ := hρ (φ n)
  change |bridgeCDF v (P (φ n)) (ρ (φ n))-_| ≤ _ at h₅
  have h₉ := abs_le.mp h₅
  have h₁₀ := abs_le.mp h₆
  rcases lt_abs.mp h₈ with h | h <;> linarith [h₉.1,h₉.2,h₁₀.1,h₁₀.2]

/-- If no test separates a law from the bridge, the distribution functions of the norms are uniformly close. -/
theorem separated_uniform_le (hv : ∀ k, 0 < v k) {P : Measure (ℕ → Bool)} {V : Type*}
    [MeasurableSpace V] {Q : Measure V}
    [IsProbabilityMeasure Q] {Y : V → List Bool → ℝ} (hY : ∀ l, Measurable fun x => Y x l) {ε δ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : ∀ ρ, bridgeCDF v P (ρ+δ) ≤ bridgeCDF v P ρ+η)
    (h : ¬WeightedSeparated (fun l : List Bool => v l.length) ε Q Y (normalRows (List Bool)) (bridgeHaar P)) (ρ : ℝ) :
    |Q.real {x | weightedNorm (fun l : List Bool => v l.length) (Y x) ≤ ρ}-bridgeCDF v P ρ| ≤ ε/δ+η := by
  have hr (l : List Bool) : 0 < (fun l : List Bool => v l.length) l := hv _
  have h₁ := (ball_compare hr hY (measurable_bridgeHaar P) h hδ hδ₁ ρ).1
  have h₂ := (ball_compare hr hY (measurable_bridgeHaar P) h hδ hδ₁ (ρ-δ)).2
  have h₃ := hm ρ
  have h₄ := hm (ρ-δ)
  rw [sub_add_cancel] at h₂ h₄
  change _ ≤ bridgeCDF v P (ρ+δ)+_ at h₁
  change bridgeCDF v P (ρ-δ) ≤ _ at h₂
  rw [abs_le]
  constructor <;> linarith

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.StickPaths
public import NonparametricBayes.SpeciesSampling.BetaPairs
public import NonparametricBayes.SpeciesSampling.PitmanYorLaw

/-! # Symmetry of the Pitman–Yor weights
GV (2017), Theorem 14.33, pp. 465–467. Both parameter ranges are covered. For a nonnegative discount all weights are positive almost surely, and the random measure with these weights and with independent locations has the law `StickParameters.law`. For a negative discount the breaks stop after finitely many steps with the value one. The weights satisfy the condition for exchanges of neighbors. Size-biased order in the sense of Definition 14.12 follows in `PitmanYorPartition`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SpeciesSampling

/-- A beta law weighted by powers of the break and of its complement is a multiple of a beta law. -/
theorem lintegral_betaMeasure_eq_ofReal_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal x^p*ENNReal.ofReal (1-x)^q*g x ∂betaMeasure a b = ENNReal.ofReal (beta (a+p) (b+q)/beta a b)*∫⁻ x, g x ∂betaMeasure (a+p) (b+q) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal x^p*ENNReal.ofReal (1-x)^q*g x :=
    ((measurable_id.ennreal_ofReal.pow_const _).mul ((measurable_const.sub measurable_id).ennreal_ofReal.pow_const _)).mul hg
  rw [lintegral_beta _ _ hm,lintegral_beta _ _ hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc,← mul_assoc (ENNReal.ofReal (beta _ _/_))]
  refine congrArg (· * g x) ?_
  by_cases hx : 0 < x ∧ x < 1
  · have h₁ : 0 < 1-x := sub_pos.mpr hx.2
    have h₂ := (beta_pos ha hb).ne'
    have h₃ := (beta_pos (α := a+p) (β := b+q) (by positivity) (by positivity)).ne'
    have h₄ : 0 ≤ beta (a+p) (b+q)/beta a b := (div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)).le
    rw [betaPDF_of_pos_lt_one hx.1 hx.2,betaPDF_of_pos_lt_one hx.1 hx.2,← ENNReal.ofReal_pow hx.1.le,← ENNReal.ofReal_pow h₁.le,← ENNReal.ofReal_mul (pow_nonneg hx.1.le _),
      ← ENNReal.ofReal_mul' (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg h₁.le _)),← ENNReal.ofReal_mul h₄]
    congr 1
    have h₅ : x^(a+p-1) = x^(a-1)*x^p := by rw [← Real.rpow_add_natCast hx.1.ne']; congr 1; ring
    have h₆ : (1-x)^(b+q-1) = (1-x)^(b-1)*(1-x)^q := by rw [← Real.rpow_add_natCast h₁.ne']; congr 1; ring
    rw [h₅,h₆]
    field_simp
  · have h₁ (a b : ℝ) : betaPDF a b x = 0 := by
      by_cases h' : 0 < x
      · exact betaPDF_eq_zero_of_one_le (not_lt.mp fun h'' => hx ⟨h',h''⟩)
      · exact betaPDF_eq_zero_of_nonpos (not_lt.mp h')
    rw [h₁,h₁,zero_mul,mul_zero]

variable {S : Type*} [MeasurableSpace S]

/-- Independent pairs with independent components form two independent sequences. -/
theorem map_fst_eq_infinitePi_prod (κ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (κ i)]
    (G : Measure S) [IsProbabilityMeasure G] :
    ((Measure.infinitePi κ).prod (locations G)).map (fun p i => (p.1 i,p.2 i)) = Measure.infinitePi fun i => (κ i).prod G := by
  have hz : Measurable fun (p : (ℕ → ℝ) × (ℕ → S)) i => (p.1 i,p.2 i) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine Measure.eq_infinitePi _ fun s t₀ ht₀ => ?_
  suffices h : ∀ t : ℕ → Set (ℝ × S), (∀ i, MeasurableSet (t i)) →
      ((Measure.infinitePi κ).prod (locations G)).map (fun p i => (p.1 i,p.2 i)) (Set.pi s t) =
        ∏ i ∈ s, (κ i).prod G (t i) by
    have h₁ := h (fun i => if i ∈ s then t₀ i else univ) fun i => by
      split_ifs with hi
      · exact ht₀ i hi
      · exact .univ
    rwa [Set.pi_congr rfl fun i hi => ite_eq_left (Finset.mem_coe.mp hi),
      Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]] at h₁
  intro t ht
  have hA : MeasurableSet (Set.pi (s : Set ℕ) t) := .pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply hz hA,Measure.prod_apply (hz hA)]
  let X (i : ℕ) (v : ℕ → ℝ) : ℝ≥0∞ := G (Prod.mk (v i) ⁻¹' t i)
  have hX (i : ℕ) : Measurable fun x : ℝ => G (Prod.mk x ⁻¹' t i) := measurable_measure_prodMk_left (ht i)
  have h₁ (v : ℕ → ℝ) : locations G (Prod.mk v ⁻¹' ((fun (p : (ℕ → ℝ) × (ℕ → S)) i => (p.1 i,p.2 i)) ⁻¹' Set.pi s t)) = ∏ i ∈ s, X i v := by
    have h₂ : Prod.mk v ⁻¹' ((fun (p : (ℕ → ℝ) × (ℕ → S)) i => (p.1 i,p.2 i)) ⁻¹' Set.pi s t) = Set.pi s fun i => Prod.mk (v i) ⁻¹' t i := rfl
    rw [h₂]
    exact Measure.infinitePi_pi _ fun i _ => measurable_prodMk_left (ht i)
  simp_rw [h₁]
  have hi : iIndepFun X (Measure.infinitePi κ) := iIndepFun_infinitePi (P := κ) (X := fun i x => G (Prod.mk x ⁻¹' t i)) hX
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s X hi fun i => (hX i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.prod_apply (ht i),← Measure.infinitePi_map_eval κ i,lintegral_map (hX i) (measurable_pi_apply i)]

section Infinite
variable (s : StickParameters)

/-- The laws of the breaks. -/
def beta_breaks (i : ℕ) : Measure ℝ := betaMeasure (1-s.discount) (s.concentration+((i : ℝ)+1)*s.discount)

instance isProbabilityMeasure_beta_breaks (i : ℕ) : IsProbabilityMeasure (beta_breaks s i) :=
  isProbabilityMeasureBeta (sub_pos.mpr s.range.2) (s.second_pos i)

/-- The law of the Pitman–Yor weights in the order of the sticks. -/
def pitmanYorWeights : Measure (ℕ → ℝ≥0∞) := stickLaw (beta_breaks s)

instance isProbabilityMeasure_pitmanYorWeights : IsProbabilityMeasure (pitmanYorWeights s) :=
    isProbabilityMeasure_stickLaw _

theorem ae_beta_breaks_open_mem_Ioo (i : ℕ) : ∀ᵐ x ∂beta_breaks s i, x ∈ Ioo (0 : ℝ) 1 :=
    ae_beta_open_interval_mem_Ioo _ _

theorem beta_breaks_mem (i : ℕ) : ∀ᵐ x ∂beta_breaks s i, x ∈ Icc (0 : ℝ) 1 :=
    (ae_beta_breaks_open_mem_Ioo s i).mono fun _ h => Ioo_subset_Icc_self h

theorem ae_beta_breaks_total_eq_one : ∀ᵐ v ∂Measure.infinitePi (beta_breaks s), ∑' i,
    stickMass v i = 1 := by
  have h :=
      ae_hasSum_pitmanYor_exhaustion (P := Measure.infinitePi (beta_breaks s)) (V := fun i v => v i)
        s.range s.lower (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id) fun i => Measure.infinitePi_map_eval _ i
  filter_upwards [h,breaks_mem (beta_breaks_mem s)] with v h hv
  exact tsum_stickMass_eq_one hv h

theorem measurableSet_total : MeasurableSet {w : ℕ → ℝ≥0∞ | ∑' i, w i = 1} :=
  measurableSet_eq_fun (Measurable.tsum fun i => measurable_pi_apply i) measurable_const

theorem ae_tsum_eq_one : ∀ᵐ w ∂pitmanYorWeights s, ∑' i, w i = 1 :=
  (ae_map_iff measurable_stickMass.aemeasurable measurableSet_total).mpr
      (ae_beta_breaks_total_eq_one s)

theorem ae_pitmanYorWeights_pos_ne_zero : ∀ᵐ w ∂pitmanYorWeights s, ∀ i, w i ≠ 0 := by
  have hm : MeasurableSet {w : ℕ → ℝ≥0∞ | ∀ i, w i ≠ 0} := by
    have h : {w : ℕ → ℝ≥0∞ | ∀ i, w i ≠ 0} = ⋂ i, {w | w i = 0}ᶜ := by ext w; simp
    rw [h]
    exact .iInter fun i => (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  refine (ae_map_iff measurable_stickMass.aemeasurable hm).mpr ?_
  have h : ∀ᵐ v ∂Measure.infinitePi (beta_breaks s), ∀ i, v i ∈ Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i => ?_
    have h' : ∀ᵐ x ∂(Measure.infinitePi (beta_breaks s)).map (fun v => v i), x ∈ Ioo (0 : ℝ) 1 := by
      rw [Measure.infinitePi_map_eval]
      exact ae_beta_breaks_open_mem_Ioo s i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h'
  filter_upwards [h] with v hv i
  exact (ENNReal.ofReal_pos.mpr (mul_pos (Finset.prod_pos fun j _ => sub_pos.mpr (hv j).2) (hv i).1)).ne'

/-- Theorem 14.33(i). The weights satisfy the condition for exchanges of neighbors, which is equivalent to the symmetry condition of Lemma 14.15 by `SizeBiased`. -/
theorem pitmanYorWeights_swapInvariant : SwapInvariant (pitmanYorWeights s) id := by
  refine stickLaw_swapInvariant (beta_breaks_mem s) (ae_beta_breaks_total_eq_one s) fun i => ?_
  have h :=
      pairSymmetric_betaMeasure_add_sub_one (1-s.discount)
        (s.concentration+(((i+1 : ℕ) : ℝ)+1)*s.discount)
  have h₁ : 1-s.discount+(s.concentration+(((i+1 : ℕ) : ℝ)+1)*s.discount)-1 = s.concentration+((i : ℝ)+1)*s.discount := by push_cast; ring
  rw [h₁] at h
  exact h

/-- The Pitman–Yor process is the species sampling process with these weights. -/
theorem law_eq_speciesLaw (G : Measure S) [IsProbabilityMeasure G] : s.law G =
    speciesLaw (pitmanYorWeights s) G := by
  have hz : Measurable fun (p : (ℕ → ℝ) × (ℕ → S)) i => (p.1 i,p.2 i) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hs : s.stream G =
      ((Measure.infinitePi (beta_breaks s)).prod (locations G)).map (fun p i => (p.1 i,p.2 i)) :=
        (map_fst_eq_infinitePi_prod (beta_breaks s) G).symm
  have hw : (pitmanYorWeights s).prod (locations G) = ((Measure.infinitePi (beta_breaks s)).prod (locations G)).map (Prod.map stickMass id) := by
    have h := Measure.map_prod_map (Measure.infinitePi (beta_breaks s)) (locations G) measurable_stickMass measurable_id
    rwa [Measure.map_id] at h
  unfold StickParameters.law speciesLaw
  rw [hs,hw,Measure.map_map (measurable_streamDraw measurable_fst measurable_snd) hz,Measure.map_map measurable_draw (measurable_stickMass.prodMap measurable_id)]
  rfl

end Infinite

section Finite
variable (σ : ℝ) (m : ℕ)

/-- The laws of the breaks for `m+1` species. The last break is one. -/
def finite_breaks (i : ℕ) : Measure ℝ := if i < m then betaMeasure (1-σ) (-((m : ℝ)+1)*σ+((i : ℝ)+1)*σ) else Measure.dirac 1

variable {σ}

theorem isProbabilityMeasure_finite_breaks (hσ : σ < 0) (i : ℕ) :
    IsProbabilityMeasure (finite_breaks σ m i) := by
  unfold finite_breaks
  split_ifs with h
  · have h₁ := finite_pitmanYor_shapes hσ m i
    exact isProbabilityMeasureBeta h₁.1 (h₁.2.mpr h)
  · infer_instance

theorem finite_breaks_mem (i : ℕ) : ∀ᵐ x ∂finite_breaks σ m i, x ∈ Icc (0 : ℝ) 1 := by
  unfold finite_breaks
  split_ifs
  · exact (ae_beta_open_interval_mem_Ioo _ _).mono fun _ h => Ioo_subset_Icc_self h
  · exact (ae_dirac_iff (p := fun x : ℝ => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc).mpr ⟨zero_le_one,le_rfl⟩

theorem ae_breaks_last_eq_one [∀ i, IsProbabilityMeasure (finite_breaks σ m i)] :
    ∀ᵐ v ∂Measure.infinitePi (finite_breaks σ m), ∀ i, m ≤ i → v i = 1 := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases h : m ≤ i
  · have h' : ∀ᵐ x ∂(Measure.infinitePi (finite_breaks σ m)).map (fun v => v i), x = 1 := by
      rw [Measure.infinitePi_map_eval,finite_breaks,ite_eq_right h.not_gt]
      exact (ae_dirac_iff (p := fun x : ℝ => x = 1) (measurableSet_singleton 1)).mpr rfl
    exact (ae_of_ae_map (measurable_pi_apply i).aemeasurable h').mono fun _ h _ => h
  · exact .of_forall fun _ h' => absurd h' h

theorem ae_breaks_total_eq_one [∀ i, IsProbabilityMeasure (finite_breaks σ m i)] :
    ∀ᵐ v ∂Measure.infinitePi (finite_breaks σ m), ∑' i, stickMass v i = 1 := by
  filter_upwards [breaks_mem (finite_breaks_mem m),ae_breaks_last_eq_one m] with v hv h
  refine tsum_stickMass_eq_one hv ?_
  have hz (i : ℕ) (hi : m < i) : stickRemainder v i = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by rw [h m le_rfl,sub_self])
  have hs := stick_sum v (m+1)
  rw [hz _ (Nat.lt_succ_self m),sub_zero] at hs
  rw [← hs]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  have hi' : m < i := by simp at hi; omega
  rw [stickWeight,hz i hi',zero_mul]

/-- Theorem 14.33(ii). With a negative discount and `m+1` species, the weights satisfy the condition for exchanges of neighbors, which is equivalent to the symmetry condition of Lemma 14.15 by `SizeBiased`. -/
theorem finiteWeights_swapInvariant [∀ i, IsProbabilityMeasure (finite_breaks σ m i)] : SwapInvariant (stickLaw (finite_breaks σ m)) id := by
  refine stickLaw_swapInvariant (finite_breaks_mem m) (ae_breaks_total_eq_one m) fun i => ?_
  unfold finite_breaks
  rcases lt_trichotomy (i+1) m with h | h | h
  · rw [ite_eq_left h,ite_eq_left (Nat.lt_of_succ_lt h)]
    have h₁ := pairSymmetric_betaMeasure_add_sub_one (1-σ) (-((m : ℝ)+1)*σ+(((i+1 : ℕ) : ℝ)+1)*σ)
    have h₂ : 1-σ+(-((m : ℝ)+1)*σ+(((i+1 : ℕ) : ℝ)+1)*σ)-1 = -((m : ℝ)+1)*σ+((i : ℝ)+1)*σ := by push_cast; ring
    rwa [h₂] at h₁
  · rw [ite_eq_right h.not_lt,ite_eq_left (by omega)]
    have h₁ := pairSymmetric_betaMeasure_sub_one (1-σ)
    have h₂ : 1-σ-1 = -((m : ℝ)+1)*σ+((i : ℝ)+1)*σ := by rw [← h]; push_cast; ring
    rwa [h₂] at h₁
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact pairSymmetric_dirac_one _

end Finite

end NonparametricBayes.SpeciesSampling

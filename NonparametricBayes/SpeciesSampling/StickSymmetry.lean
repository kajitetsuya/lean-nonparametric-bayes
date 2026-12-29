/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SequentialPicks
public import NonparametricBayes.Dirichlet.AtomicSeries
public import Mathlib.Probability.ProductMeasure

/-! # Independent sticks in size-biased order
GV (2017), Lemma 14.15 and the proof of Theorem 14.33, pp. 451 and 466. For independent breaks, the symmetry condition of size-biased order follows from a condition on the laws of adjacent breaks. The break laws need no density, so a last break with the value one is included.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SpeciesSampling

section Update
variable {E : Type*} [MeasurableSpace E] (η : ℕ → Measure E) [∀ i, IsProbabilityMeasure (η i)] (m : ℕ) (ν : Measure E) [IsProbabilityMeasure ν]

instance isProbabilityMeasure_update (i : ℕ) : IsProbabilityMeasure (Function.update η m ν i) := by
  by_cases h : i = m
  · subst h
    rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

omit [MeasurableSpace E] in
theorem weightedUpdate_preimage (s : Finset ℕ) (t : ℕ → Set E) :
    (fun p : (ℕ → E) × E => Function.update p.1 m p.2) ⁻¹' (Set.pi s t) = Set.pi (s.erase m) t ×ˢ (if m ∈ s then t m else univ) := by
  ext p
  simp only [mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_erase]
  constructor
  · refine fun h => ⟨fun k hk => ?_,?_⟩
    · have := h k hk.2
      rwa [Function.update_of_ne hk.1] at this
    · split_ifs with hm
      · have := h m hm
        rwa [Function.update_self] at this
      · trivial
  · intro h k hk
    by_cases hkm : k = m
    · subst hkm
      rw [Function.update_self]
      have := h.2
      rwa [ite_eq_left hk] at this
    · rw [Function.update_of_ne hkm]
      exact h.1 k ⟨hkm,hk⟩

theorem measurable_updateAt : Measurable fun p : (ℕ → E) × E => Function.update p.1 m p.2 := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i = m
  · subst h
    simpa using measurable_snd
  · have h₁ : Measurable fun p : (ℕ → E) × E => p.1 i := (measurable_pi_apply i).comp measurable_fst
    simpa [Function.update_of_ne h] using h₁

/-- A new independent draw at one coordinate of a product measure replaces the factor of this coordinate. -/
theorem map_update_fst_eq_infinitePi_update :
    ((Measure.infinitePi η).prod ν).map (fun p => Function.update p.1 m p.2) =
      Measure.infinitePi (Function.update η m ν) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have h₁ : MeasurableSet (if m ∈ s then t m else univ) := by
    split_ifs with hm
    · exact ht m hm
    · exact .univ
  rw [Measure.map_apply (measurable_updateAt m) (.pi s.countable_toSet fun i hi => ht i (Finset.mem_coe.mp hi)),weightedUpdate_preimage,Measure.prod_prod,Measure.infinitePi_pi _ fun i hi => ht i (Finset.mem_of_mem_erase hi)]
  have h₂ : ∏ i ∈ s.erase m, η i (t i) = ∏ i ∈ s.erase m, Function.update η m ν i (t i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h₂]
  by_cases hm : m ∈ s
  · rw [ite_eq_left hm,← Finset.prod_erase_mul _ _ hm,Function.update_self]
  · rw [ite_eq_right hm,measure_univ,mul_one,Finset.erase_eq_of_notMem hm]

theorem lintegral_update {F : (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂Measure.infinitePi (Function.update η m ν) = ∫⁻ v, ∫⁻ s, F (Function.update v m s) ∂ν ∂Measure.infinitePi η := by
  have h : Measurable fun p : (ℕ → E) × E => F (Function.update p.1 m p.2) := hF.comp (measurable_updateAt m)
  rw [← map_update_fst_eq_infinitePi_update,lintegral_map hF (measurable_updateAt m),
      lintegral_prod _ h.aemeasurable]

theorem lintegral_resample {F : (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂Measure.infinitePi η = ∫⁻ v, ∫⁻ s, F (Function.update v m s) ∂η m ∂Measure.infinitePi η := by
  refine Eq.trans ?_ (lintegral_update η m (η m) hF)
  congr 2
  exact (Function.update_eq_self m η).symm

end Update

/-- Two independent breaks with the laws `μ` and `ν` give two sticks that are exchangeable under the law weighted by the length left after the first break. -/
def PairSymmetric (μ ν : Measure ℝ) : Prop :=
  ∀ Φ : ℝ × ℝ → ℝ≥0∞, Measurable Φ →
    ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*Φ ((1-s)*t,s) ∂ν ∂μ = ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*Φ (s,(1-s)*t) ∂ν ∂μ

/-- The masses with the sticks `m` and `m+1` equal to the parts `x` and `y` of the length left before them. -/
def pairStick (m : ℕ) (v : ℕ → ℝ) (x y : ℝ) (i : ℕ) : ℝ≥0∞ :=
  if i < m then stickMass v i else ENNReal.ofReal (stickRemainder v m)*
    if i = m then ENNReal.ofReal x else if i = m+1 then ENNReal.ofReal y else ENNReal.ofReal (1-x-y)*ENNReal.ofReal ((∏ j ∈ Finset.Ico (m+2) i, (1-v j))*v i)

theorem exchange_eq_pairStick (m : ℕ) (v : ℕ → ℝ) (x y : ℝ) : exchange m (pairStick m v x y) =
    pairStick m v y x := by
  funext i
  unfold exchange
  have h : Equiv.swap m (m+1) i = if i = m then m+1 else if i = m+1 then m else i := by rw [Equiv.swap_apply_def]
  rw [h]
  have h₁ : 1-x-y = 1-y-x := by ring
  rcases lt_trichotomy i m with h₂ | h₂ | h₂
  · simp [pairStick,h₂,h₂.ne,(h₂.trans (Nat.lt_succ_self m)).ne]
  · subst h₂
    simp [pairStick]
  · by_cases h₃ : i = m+1
    · subst h₃
      simp [pairStick]
    · simp [pairStick,h₂.ne',h₃,h₂.not_gt,h₁]

theorem measurable_remainder (n : ℕ) : Measurable fun v : ℕ → ℝ => stickRemainder v n :=
  Finset.measurable_fun_prod _ fun j _ => measurable_const.sub (measurable_pi_apply j)

theorem measurable_pairStick (m : ℕ) : Measurable fun p : (ℕ → ℝ) × ℝ × ℝ => pairStick m p.1 p.2.1 p.2.2 := by
  refine Measurable.of_eval fun i => ?_
  have h₁ : Measurable fun p : (ℕ → ℝ) × ℝ × ℝ => stickMass p.1 i := ((measurable_pi_apply i).comp measurable_stickMass).comp measurable_fst
  have h₂ : Measurable fun p : (ℕ → ℝ) × ℝ × ℝ => ENNReal.ofReal (stickRemainder p.1 m) := ((measurable_remainder m).comp measurable_fst).ennreal_ofReal
  have h₃ : Measurable fun p : (ℕ → ℝ) × ℝ × ℝ => ENNReal.ofReal ((∏ j ∈ Finset.Ico (m+2) i, (1-p.1 j))*p.1 i) := by
    have h : Measurable fun v : ℕ → ℝ => ∏ j ∈ Finset.Ico (m+2) i, (1-v j) := Finset.measurable_fun_prod _ fun j _ => measurable_const.sub (measurable_pi_apply j)
    have h' : Measurable fun v : ℕ → ℝ => (∏ j ∈ Finset.Ico (m+2) i, (1-v j))*v i := h.mul (measurable_pi_apply i)
    exact (h'.comp measurable_fst).ennreal_ofReal
  unfold pairStick
  split_ifs
  · exact h₁
  · exact h₂.mul measurable_snd.fst.ennreal_ofReal
  · exact h₂.mul measurable_snd.snd.ennreal_ofReal
  · exact h₂.mul (((measurable_const.sub measurable_snd.fst).sub measurable_snd.snd).ennreal_ofReal.mul h₃)

theorem remainder_congr {v w : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, v i = w i) : stickRemainder v n = stickRemainder w n :=
  Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The masses after new breaks at the positions `m` and `m+1`. -/
theorem stickMass_update (m : ℕ) {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc 0 1) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    stickMass (Function.update (Function.update v m s) (m+1) t) = pairStick m v s ((1-s)*t) := by
  let u := Function.update (Function.update v m s) (m+1) t
  have hu {i : ℕ} (h : i ≠ m) (h' : i ≠ m+1) : u i = v i := by simp [u,h,h']
  have hum : u m = s := by simp [u]
  have hum' : u (m+1) = t := by simp [u]
  have hr {i : ℕ} (hi : i ≤ m) : stickRemainder u i = stickRemainder v i := remainder_congr fun j hj => hu (by omega) (by omega)
  have h₀ : 0 ≤ stickRemainder v m := (stickRemainder_mem hv m).1
  have hr₁ : stickRemainder u (m+1) = stickRemainder v m*(1-s) := by rw [stickRemainder_succ,hr le_rfl,hum]
  have hr₂ : stickRemainder u (m+2) = stickRemainder v m*(1-s-(1-s)*t) := by
    rw [stickRemainder_succ,hr₁,hum']
    ring
  have h₁ : 0 ≤ 1-s-(1-s)*t := by nlinarith [hs.1,hs.2,ht.1,ht.2,mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)]
  change stickMass u = _
  funext i
  unfold pairStick stickMass stickWeight
  rcases lt_trichotomy i m with h | h | h
  · rw [ite_eq_left h,hr h.le,hu h.ne (by omega)]
  · subst h
    rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,hr le_rfl,hum,ENNReal.ofReal_mul h₀]
  · rw [ite_eq_right h.not_gt,ite_eq_right h.ne']
    by_cases h' : i = m+1
    · subst h'
      rw [ite_eq_left rfl,hr₁,hum',mul_assoc,ENNReal.ofReal_mul h₀]
    · have h₂ : stickRemainder u i = stickRemainder u (m+2)*∏ j ∈ Finset.Ico (m+2) i, (1-v j) := by
        have h₃ : ∏ j ∈ Finset.Ico (m+2) i, (1-v j) = ∏ j ∈ Finset.Ico (m+2) i, (1-u j) :=
          Finset.prod_congr rfl fun j hj => by rw [hu (by have := Finset.mem_Ico.mp hj; omega) (by have := Finset.mem_Ico.mp hj; omega)]
        rw [h₃]
        exact (Finset.prod_range_mul_prod_Ico (fun j => 1-u j) (by omega : m+2 ≤ i)).symm
      rw [ite_eq_right h',h₂,hr₂,hu h.ne' h',mul_assoc,mul_assoc,ENNReal.ofReal_mul h₀,ENNReal.ofReal_mul h₁]

/-- When the sticks use the full length, the mass left after `n` sticks is the length left after `n` breaks. -/
theorem tailMass_eq_ofReal_stickRemainder {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc 0 1)
    (h : ∑' i, stickMass v i = 1) (n : ℕ) :
    tailMass id (stickMass v) n = ENNReal.ofReal (stickRemainder v n) := by
  have h₁ : ∑ i ∈ Finset.range n, stickMass v i+tailMass id (stickMass v) n = 1 := (Summable.sum_add_tsum_nat_add' (f := stickMass v) (k := n) CompleteLattice.summable).trans h
  have h₂ : ∑ i ∈ Finset.range n, stickMass v i = ENNReal.ofReal (1-stickRemainder v n) := by
    rw [← stick_sum,ENNReal.ofReal_sum_of_nonneg fun i _ => stickWeight_nonneg hv i]
    rfl
  have h₃ : ENNReal.ofReal (1-stickRemainder v n)+ENNReal.ofReal (stickRemainder v n) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (stickRemainder_mem hv n).2) (stickRemainder_mem hv n).1,sub_add_cancel,ENNReal.ofReal_one]
  rw [h₂] at h₁
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (h₁.trans h₃.symm)

variable (κ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (κ i)]

/-- The law of the masses of independent sticks. -/
def stickLaw : Measure (ℕ → ℝ≥0∞) := (Measure.infinitePi κ).map stickMass

instance isProbabilityMeasure_stickLaw : IsProbabilityMeasure (stickLaw κ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_stickMass.aemeasurable).mpr inferInstance

variable {κ}

theorem breaks_mem (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1) : ∀ᵐ v ∂Measure.infinitePi κ, ∀ i, v i ∈ Icc (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  have h : ∀ᵐ s ∂(Measure.infinitePi κ).map (fun v => v i), s ∈ Icc (0 : ℝ) 1 := by
    rw [Measure.infinitePi_map_eval]
    exact hκ i
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

theorem lintegral_tail_stick (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1) (h₁ : ∀ᵐ v ∂Measure.infinitePi κ, ∑' i, stickMass v i = 1) (m : ℕ) {F : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, tailMass id w (m+1)*F w ∂stickLaw κ =
      ∫⁻ v, ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*(ENNReal.ofReal (stickRemainder v m)*F (pairStick m v s ((1-s)*t))) ∂κ (m+1) ∂κ m ∂Measure.infinitePi κ := by
  let G (v : ℕ → ℝ) : ℝ≥0∞ := ENNReal.ofReal (stickRemainder v (m+1))*F (stickMass v)
  have hG : Measurable G := (measurable_remainder _).ennreal_ofReal.mul (hF.comp measurable_stickMass)
  have hG' : Measurable fun p : (ℕ → ℝ) × ℝ => G (Function.update p.1 (m+1) p.2) := hG.comp (measurable_updateAt _)
  have ht : Measurable fun w : ℕ → ℝ≥0∞ => tailMass id w (m+1)*F w := (measurable_tailMass measurable_id _).mul hF
  unfold stickLaw
  rw [lintegral_map ht measurable_stickMass]
  have h₂ : ∫⁻ v, tailMass id (stickMass v) (m+1)*F (stickMass v) ∂Measure.infinitePi κ = ∫⁻ v, G v ∂Measure.infinitePi κ := by
    refine lintegral_congr_ae ?_
    filter_upwards [breaks_mem hκ,h₁] with v hv h₁
    rw [tailMass_eq_ofReal_stickRemainder hv h₁]
  rw [h₂,lintegral_resample κ (m+1) hG,lintegral_resample κ m hG'.lintegral_prod_right']
  refine lintegral_congr_ae ?_
  filter_upwards [breaks_mem hκ] with v hv
  refine lintegral_congr_ae ?_
  filter_upwards [hκ m] with s hs
  refine lintegral_congr_ae ?_
  filter_upwards [hκ (m+1)] with t ht
  have h₃ : stickRemainder (Function.update (Function.update v m s) (m+1) t) (m+1) = stickRemainder v m*(1-s) := by
    rw [remainder_congr (w := Function.update v m s) fun i hi => Function.update_of_ne hi.ne _ _,stickRemainder_succ,
      remainder_congr (w := v) fun i hi => Function.update_of_ne hi.ne _ _,Function.update_self]
  change ENNReal.ofReal _*F _ = _
  rw [h₃,stickMass_update m hv hs ht,mul_comm (stickRemainder v m),ENNReal.ofReal_mul (sub_nonneg.mpr hs.2),mul_assoc]

theorem measurable_pairStick_section (m : ℕ) (v : ℕ → ℝ) {F : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (stickRemainder v m)*F (pairStick m v p.1 p.2) := by
  have h₀ : Measurable fun p : ℝ × ℝ => (v,p) := measurable_const.prodMk measurable_id
  have h := (measurable_pairStick m).comp h₀
  have h' : Measurable fun p : ℝ × ℝ => F (pairStick m v p.1 p.2) := hF.comp h
  exact h'.const_mul _

omit [∀ i, IsProbabilityMeasure (κ i)] in
theorem exchange_pair_eq {m : ℕ} (hp : PairSymmetric (κ m) (κ (m+1))) (v : ℕ → ℝ)
    {F : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*(ENNReal.ofReal (stickRemainder v m)*F (exchange m (pairStick m v s ((1-s)*t)))) ∂κ (m+1) ∂κ m =
      ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*(ENNReal.ofReal (stickRemainder v m)*F (pairStick m v s ((1-s)*t))) ∂κ (m+1) ∂κ m := by
  simp only [exchange_eq_pairStick]
  exact hp _ (measurable_pairStick_section m v hF)

/-- Independent sticks satisfy the symmetry condition of size-biased order if each pair of adjacent breaks does. -/
theorem stickLaw_swapInvariant (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1) (h₁ : ∀ᵐ v ∂Measure.infinitePi κ, ∑' i, stickMass v i = 1)
    (hp : ∀ i, PairSymmetric (κ i) (κ (i+1))) : SwapInvariant (stickLaw κ) id := by
  intro m F hF
  have hFx : Measurable fun w : ℕ → ℝ≥0∞ => F (exchange m w) := hF.comp (measurable_exchange m)
  have hl := lintegral_tail_stick hκ h₁ m hFx
  have hr := lintegral_tail_stick hκ h₁ m hF
  rw [hl,hr]
  exact lintegral_congr fun v => exchange_pair_eq (hp m) v hF

end NonparametricBayes.SpeciesSampling

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorPartition
public import NonparametricBayes.DirichletLimit.EnvelopeMean

/-! # Moments of integrals under a species sampling process
GV (2017), Proposition 14.34, p. 467, for the mean and the variance. The mean and the second moments of two integrals are given for nonnegative functions. The variance is given for real functions that are square integrable under the center measure. It is the variance under the center measure, multiplied by the probability that two observations have the same label. The center measure can have atoms, and then two observations with different labels can be equal. The covariance of two real functions is not stated. The results for the Pitman–Yor process are for a nonnegative discount.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SpeciesSampling

open BridgeLimit (atMeasure measurable_atMeasure)

variable {S : Type*} [MeasurableSpace S] {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ]

/-- The probability that two observations have the same label, for weights in size-biased order. -/
def tieProbability (ρ : Measure (ℕ → ℝ≥0∞)) : ℝ≥0∞ := pathProbability ρ ![0,0]

/-- The probability that two observations have different labels, for weights in size-biased order. -/
def splitProbability (ρ : Measure (ℕ → ℝ≥0∞)) : ℝ≥0∞ := pathProbability ρ ![0,1]

theorem isPath_two {c : Fin 2 → ℕ} (h : IsPath c) : c = ![0,0] ∨ c = ![0,1] := by
  have h₀ : c 0 = 0 := Nat.le_zero.mp h.1.2
  have h₁ : c 1 ≤ 1 := by
    refine h.2.trans (Finset.sup_le fun i _ => ?_)
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    change c 0+1 ≤ 1
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with h₂ | h₂
  · refine .inl (funext fun i => ?_)
    fin_cases i
    · exact h₀
    · exact h₂
  · refine .inr (funext fun i => ?_)
    fin_cases i
    · exact h₀
    · exact h₂

theorem tsum_two {F : (Fin 2 → ℕ) → ℝ≥0∞} (hF : ∀ c, ¬IsPath c → F c = 0) : ∑' c, F c = F ![0,0]+F ![0,1] := by
  have h : (![0,0] : Fin 2 → ℕ) ≠ ![0,1] := fun h => by simpa using congrFun h 1
  rw [tsum_eq_sum (s := {![0,0],![0,1]}),Finset.sum_pair h]
  intro c hc
  refine hF c fun h₁ => hc ?_
  rcases isPath_two h₁ with h₂ | h₂ <;> simp [h₂]

/-- The second moments of integrals of nonnegative functions. -/
theorem lintegral_speciesLaw_eq_tieProbability (hs : SwapInvariant ρ id)
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) (G : Measure S) [IsProbabilityMeasure G] {g h : S → ℝ≥0∞}
      (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ P, (∫⁻ x, g x ∂(P : Measure S))*(∫⁻ x, h x ∂(P : Measure S)) ∂speciesLaw ρ G =
      tieProbability ρ*∫⁻ x, g x*h x ∂G+splitProbability ρ*((∫⁻ x, g x ∂G)*∫⁻ x, h x ∂G) := by
  let F (p : ProbabilityMeasure S × (Fin 2 → S)) : ℝ≥0∞ := g (p.2 0)*h (p.2 1)
  have hF₀ : Measurable fun x : Fin 2 → S => g (x 0)*h (x 1) := (hg.comp (measurable_pi_apply 0)).mul (hh.comp (measurable_pi_apply 1))
  have hF : Measurable F := hF₀.comp measurable_snd
  have hp (P : ProbabilityMeasure S) : ∫⁻ x, F (P,x) ∂(Measure.pi fun _ : Fin 2 => (P : Measure S)) = (∫⁻ x, g x ∂(P : Measure S))*∫⁻ x, h x ∂(P : Measure S) := by
    have h₂ := (measurePreserving_finTwoArrow (P : Measure S)).symm.lintegral_comp hF₀
    refine h₂.symm.trans ?_
    exact lintegral_prod_mul hg.aemeasurable hh.aemeasurable
  have hm : Measurable fun P : ProbabilityMeasure S => (∫⁻ x, g x ∂(P : Measure S))*∫⁻ x, h x ∂(P : Measure S) :=
    ((Measure.measurable_lintegral hg).comp measurable_subtypeVal).mul ((Measure.measurable_lintegral hh).comp measurable_subtypeVal)
  have hj := species_joint_eq hs h₁ G hF
  simp only [hp] at hj
  unfold speciesLaw
  rw [lintegral_map hm measurable_draw,hj,tsum_two fun c hc => by simp [pathWeight_eq_zero _ _ hc]]
  have hterm (c : Fin 2 → ℕ) : ∫⁻ z, pathWeight id z.1 c*F (draw z,fun i => z.2 (c i)) ∂ρ.prod (locations G) = pathProbability ρ c*∫⁻ θ, g (θ (c 0))*h (θ (c 1)) ∂locations G := by
    have h₂ : Measurable fun θ : ℕ → S => g (θ (c 0))*h (θ (c 1)) := (hg.comp (measurable_pi_apply _)).mul (hh.comp (measurable_pi_apply _))
    exact lintegral_prod_mul (measurable_pathWeight measurable_id c).aemeasurable h₂.aemeasurable
  rw [hterm,hterm]
  have he (i : ℕ) : (locations G).map (fun θ => θ i) = G := Measure.infinitePi_map_eval _ i
  have h₃ : ∫⁻ θ, g (θ 0)*h (θ 0) ∂locations G = ∫⁻ x, g x*h x ∂G := by
    have h₄ := lintegral_map (μ := locations G) (hg.mul hh) (measurable_pi_apply 0)
    rw [he] at h₄
    exact h₄.symm
  have h₅ : ∫⁻ θ, g (θ 0)*h (θ 1) ∂locations G = (∫⁻ x, g x ∂G)*∫⁻ x, h x ∂G := by
    have hi : IndepFun (fun θ : ℕ → S => g (θ 0)) (fun θ => h (θ 1)) (locations G) :=
      ((iIndepFun_infinitePi (P := fun _ : ℕ => G) (X := fun _ => id) fun _ => measurable_id).indepFun zero_ne_one).comp hg hh
    have h₆ := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hg.comp (measurable_pi_apply 0)) (hh.comp (measurable_pi_apply 1)) hi
    have hg' := lintegral_map (μ := locations G) hg (measurable_pi_apply 0)
    have hh' := lintegral_map (μ := locations G) hh (measurable_pi_apply 1)
    rw [he] at hg' hh'
    rw [hg',hh']
    exact h₆
  exact congrArg₂ (· + ·) (congrArg _ h₃) (congrArg _ h₅)

theorem tieProbability_add_splitProbability_eq_one (hs : SwapInvariant ρ id)
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) : tieProbability ρ+splitProbability ρ = 1 := by
  have h :=
      lintegral_speciesLaw_eq_tieProbability hs h₁ (Measure.dirac ()) (g := fun _ => 1)
        (h := fun _ => 1) measurable_const measurable_const
  simpa using h.symm

/-- The mean of a species sampling process is the center measure. -/
theorem lintegral_speciesLaw_eq_lintegral (hs : SwapInvariant ρ id) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ P, ∫⁻ x, g x ∂(P : Measure S) ∂speciesLaw ρ G = ∫⁻ x, g x ∂G := by
  have h := lintegral_speciesLaw_eq_tieProbability hs h₁ G hg (h := fun _ => 1) measurable_const
  simp only [lintegral_one,measure_univ,mul_one] at h
  rw [h,← add_mul,tieProbability_add_splitProbability_eq_one hs h₁,one_mul]

theorem tieProbability_eq (s : StickParameters) : tieProbability (pitmanYorWeights s) =
    ENNReal.ofReal ((1-s.discount)/(s.concentration+1)) := by
  have hc : IsPath (![0,0] : Fin 2 → ℕ) := ⟨⟨trivial,Nat.zero_le _⟩,Nat.zero_le _⟩
  have hh : height (![0,0] : Fin 2 → ℕ) = 1 := by decide
  have hl : labelCount (![0,0] : Fin 2 → ℕ) 0 = 2 := by decide
  unfold tieProbability
  rw [pitmanYor_pathProbability_eq s hc]
  unfold pitmanYorProbability
  rw [hh]
  simp [hl,rising]
  ring_nf

theorem splitProbability_eq (s : StickParameters) : splitProbability (pitmanYorWeights s) =
    ENNReal.ofReal ((s.concentration+s.discount)/(s.concentration+1)) := by
  have hc : IsPath (![0,1] : Fin 2 → ℕ) := ⟨⟨trivial,Nat.zero_le _⟩,by decide⟩
  have hh : height (![0,1] : Fin 2 → ℕ) = 2 := by decide
  have hl : labelCount (![0,1] : Fin 2 → ℕ) 0 = 1 := by decide
  have hl' : labelCount (![0,1] : Fin 2 → ℕ) 1 = 1 := by decide
  unfold splitProbability
  rw [pitmanYor_pathProbability_eq s hc]
  unfold pitmanYorProbability
  rw [hh]
  simp [Finset.prod_range_succ,hl,hl',rising]

/-- The integral of a square integrable function has a second moment, and its variance is the variance under the center measure, multiplied by the probability that two observations have the same label. -/
theorem species_variance (hs : SwapInvariant ρ id) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) (G : Measure S) [IsProbabilityMeasure G] {f : S → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 G) :
    (∀ᵐ P : ProbabilityMeasure S ∂speciesLaw ρ G, Integrable f (P : Measure S)) ∧ Integrable (fun P => (atMeasure f P-∫ x, f x ∂G)^2) (speciesLaw ρ G) ∧
      ∫ P, (atMeasure f P-∫ x, f x ∂G)^2 ∂speciesLaw ρ G = (tieProbability ρ).toReal*∫ x, (f x-∫ y, f y ∂G)^2 ∂G := by
  let u (x : S) : ℝ := f x-∫ y, f y ∂G
  let a (x : S) : ℝ≥0∞ := ENNReal.ofReal (u x)
  let b (x : S) : ℝ≥0∞ := ENNReal.ofReal (-u x)
  let t := tieProbability ρ
  let q := splitProbability ρ
  let L (g : S → ℝ≥0∞) (P : ProbabilityMeasure S) : ℝ≥0∞ := ∫⁻ x, g x ∂(P : Measure S)
  have htq : t+q = 1 := tieProbability_add_splitProbability_eq_one hs h₁
  have ht : t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (htq ▸ le_self_add)
  have hq : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (htq ▸ le_add_self)
  have hu : Measurable u := hf.sub_const _
  have hu₂ : MemLp u 2 G := hf₂.sub (memLp_const _)
  have hu₁ : Integrable u G := hu₂.integrable one_le_two
  have husq : Integrable (fun x => u x^2) G := hu₂.integrable_sq
  have ha : Measurable a := hu.ennreal_ofReal
  have hb : Measurable b := hu.neg.ennreal_ofReal
  have hLm {g : S → ℝ≥0∞} (hg : Measurable g) : Measurable (L g) := (Measure.measurable_lintegral hg).comp measurable_subtypeVal
  have hafin : ∫⁻ x, a x ∂G ≠ ∞ := hu₁.lintegral_lt_top.ne
  have hbfin : ∫⁻ x, b x ∂G ≠ ∞ := hu₁.neg.lintegral_lt_top.ne
  have hreal {g h : S → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) (h₂ : ∫⁻ x, g x*h x ∂G ≠ ∞) (h₃ : ∫⁻ x, g x ∂G ≠ ∞) (h₄ : ∫⁻ x, h x ∂G ≠ ∞) :
      Integrable (fun P => (L g P).toReal*(L h P).toReal) (speciesLaw ρ G) ∧
        ∫ P, (L g P).toReal*(L h P).toReal ∂speciesLaw ρ G = t.toReal*(∫⁻ x, g x*h x ∂G).toReal+q.toReal*((∫⁻ x, g x ∂G).toReal*(∫⁻ x, h x ∂G).toReal) := by
    have h₅ := lintegral_speciesLaw_eq_tieProbability hs h₁ G hg hh
    have h₆ : t*∫⁻ x, g x*h x ∂G+q*((∫⁻ x, g x ∂G)*∫⁻ x, h x ∂G) ≠ ∞ := by finiteness
    have h₇ : Measurable fun P => L g P*L h P := (hLm hg).mul (hLm hh)
    have h₈ : ∫⁻ P, L g P*L h P ∂speciesLaw ρ G ≠ ∞ := h₅.trans_ne h₆
    simp only [← ENNReal.toReal_mul]
    refine ⟨integrable_toReal_of_lintegral_ne_top h₇.aemeasurable h₈,?_⟩
    rw [integral_toReal h₇.aemeasurable (ae_lt_top h₇ h₈)]
    refine (congrArg ENNReal.toReal h₅).trans ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul]
  have haa (x : S) : a x*a x ≤ ENNReal.ofReal (u x^2) := by
    rcases le_total 0 (u x) with h | h
    · simp only [a]
      rw [← ENNReal.ofReal_mul h,sq]
    · simp [a,ENNReal.ofReal_of_nonpos h]
  have hbb (x : S) : b x*b x ≤ ENNReal.ofReal (u x^2) := by
    rcases le_total 0 (u x) with h | h
    · simp [b,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    · simp only [b]
      rw [← ENNReal.ofReal_mul (neg_nonneg.mpr h)]
      exact (congrArg ENNReal.ofReal (by ring)).le
  have hab (x : S) : a x*b x = 0 := by
    rcases le_total 0 (u x) with h | h
    · simp [b,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    · simp [a,ENNReal.ofReal_of_nonpos h]
  have hsum (x : S) : a x*a x+b x*b x = ENNReal.ofReal (u x^2) := by
    rcases le_total 0 (u x) with h | h
    · simp only [a,b]
      rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),mul_zero,add_zero,← ENNReal.ofReal_mul h,sq]
    · simp only [a,b]
      rw [ENNReal.ofReal_of_nonpos h,mul_zero,zero_add,← ENNReal.ofReal_mul (neg_nonneg.mpr h)]
      exact congrArg ENNReal.ofReal (by ring)
  have hsq : ∫⁻ x, ENNReal.ofReal (u x^2) ∂G ≠ ∞ := husq.lintegral_lt_top.ne
  have haafin : ∫⁻ x, a x*a x ∂G ≠ ∞ := ne_top_of_le_ne_top hsq (lintegral_mono haa)
  have hbbfin : ∫⁻ x, b x*b x ∂G ≠ ∞ := ne_top_of_le_ne_top hsq (lintegral_mono hbb)
  have habfin : ∫⁻ x, a x*b x ∂G = 0 := by simp [hab]
  obtain ⟨i₁,e₁⟩ := hreal ha ha haafin hafin hafin
  obtain ⟨i₂,e₂⟩ := hreal hb hb hbbfin hbfin hbfin
  obtain ⟨i₃,e₃⟩ := hreal ha hb (habfin.trans_ne ENNReal.zero_ne_top) hafin hbfin
  have hint : ∀ᵐ P : ProbabilityMeasure S ∂speciesLaw ρ G, Integrable u (P : Measure S) := by
    have hn : Measurable fun x => ‖u x‖ₑ := hu.eNorm
    have h₂ := lintegral_speciesLaw_eq_lintegral hs h₁ G hn
    have h₃ : ∫⁻ x, ‖u x‖ₑ ∂G ≠ ∞ := hu₁.2.ne
    filter_upwards [ae_lt_top (hLm hn) (h₂.trans_ne h₃)] with P hP
    exact ⟨hu.aestronglyMeasurable,hP⟩
  have hfP : ∀ᵐ P : ProbabilityMeasure S ∂speciesLaw ρ G, Integrable f (P : Measure S) := by
    filter_upwards [hint] with P hP
    refine (hP.add (integrable_const (∫ y, f y ∂G))).congr (ae_of_all _ fun x => ?_)
    exact sub_add_cancel _ _
  have hc : (fun P => (atMeasure f P-∫ x, f x ∂G)^2) =ᵐ[speciesLaw ρ G] fun P => (L a P).toReal*(L a P).toReal+(L b P).toReal*(L b P).toReal-2*((L a P).toReal*(L b P).toReal) := by
    filter_upwards [hint,hfP] with P hP hP'
    have h₂ : atMeasure f P-∫ x, f x ∂G = ∫ x, u x ∂(P : Measure S) := by
      simp only [u]
      rw [integral_sub hP' (integrable_const _),integral_const,probReal_univ,one_smul]
      rfl
    have h₃ : ∫ x, u x ∂(P : Measure S) = (L a P).toReal-(L b P).toReal := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hP
    rw [h₂,h₃]
    ring
  have hi := (i₁.add i₂).sub (i₃.const_mul 2)
  refine ⟨hfP,hi.congr hc.symm,?_⟩
  have h₀ : (∫⁻ x, a x ∂G).toReal-(∫⁻ x, b x ∂G).toReal = 0 := by
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu₁]
    simp only [u]
    rw [integral_sub (hf₂.integrable one_le_two) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have h₂ : (∫⁻ x, a x*a x ∂G).toReal+(∫⁻ x, b x*b x ∂G).toReal = ∫ x, u x^2 ∂G := by
    have hm : Measurable fun x => a x*a x := ha.mul ha
    rw [← ENNReal.toReal_add haafin hbbfin,← lintegral_add_left hm]
    simp only [hsum]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) husq.aestronglyMeasurable).symm
  have h₃ : (∫⁻ x, a x ∂G).toReal = (∫⁻ x, b x ∂G).toReal := sub_eq_zero.mp h₀
  have e₄ := (integral_sub (i₁.add i₂) (i₃.const_mul 2)).trans (congrArg₂ (· - ·) (integral_add i₁ i₂) (integral_const_mul 2 _))
  refine (integral_congr_ae hc).trans (e₄.trans ?_)
  rw [e₁,e₂,e₃,habfin,ENNReal.toReal_zero,h₃]
  change _ = t.toReal*∫ x, u x^2 ∂G
  rw [← h₂]
  ring

/-- Proposition 14.34 for the variance. For nonnegative functions, the mean is given by
`lintegral_speciesLaw_eq_lintegral`. -/
theorem pitmanYor_variance (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] {f : S → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 G) :
    (∀ᵐ P : ProbabilityMeasure S ∂s.law G, Integrable f (P : Measure S)) ∧ Integrable (fun P => (atMeasure f P-∫ x, f x ∂G)^2) (s.law G) ∧
      ∫ P, (atMeasure f P-∫ x, f x ∂G)^2 ∂s.law G = (1-s.discount)/(s.concentration+1)*∫ x, (f x-∫ y, f y ∂G)^2 ∂G := by
  have h := species_variance (pitmanYorWeights_swapInvariant s) (ae_tsum_eq_one s) G hf hf₂
  rw [tieProbability_eq,
      ENNReal.toReal_ofReal (div_nonneg (sub_pos.mpr s.range.2).le (concentration_pos s).le)] at h
  simp only [law_eq_speciesLaw]
  exact h

end NonparametricBayes.SpeciesSampling

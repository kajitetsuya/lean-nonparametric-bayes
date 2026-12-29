/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.SurvivalData
import NonparametricBayes.Survival.BetaProcess

/-! # The Bernstein–von Mises theorem in the random censoring model
GV (2017), Theorem 13.23, p. 417, and Example 13.26, p. 418. The survival times have a law F without atoms, and the censoring times have a law G and may be infinite. The variance function of the limit is the integral of 1/(F̄Ḡ)₋ under the cumulative hazard measure of F. The conditions on the prior hold for beta processes.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.HazardTheorem
open HazardMoments hiding moment
open JumpMoments HazardPaths SmoothPrior HazardLimit SurvivalData RandomCensoring HazardProcess ProcessLaw HazardMarks HazardSums

/-- The law of one right censored observation: the minimum of the survival time and the censoring time, and the indicator of a failure. -/
def observed (F : Measure ℝ) (G : Measure EReal) : Measure (ℝ × Bool) := (G.prod F).map fun p => record (p.1,(p.2 : EReal))

theorem measurable_observe : Measurable fun p : EReal × ℝ => record (p.1,(p.2 : EReal)) := measurable_record.comp (measurable_fst.prodMk (measurable_coe_real_ereal.comp measurable_snd))

variable (F : Measure ℝ) [IsProbabilityMeasure F] (G : Measure EReal) [IsProbabilityMeasure G]

instance : IsProbabilityMeasure (observed F G) := (Measure.isProbabilityMeasure_map_iff measurable_observe.aemeasurable).mpr inferInstance

theorem lintegral_observed {f : ℝ × Bool → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂observed F G = ∫⁻ x, (∫⁻ c, f (record (c,(x : EReal))) ∂G) ∂F := by
  have hm : Measurable fun p : EReal × ℝ => f (record (p.1,(p.2 : EReal))) := hf.comp measurable_observe
  rw [observed,lintegral_map hf measurable_observe,lintegral_prod_symm _ hm.aemeasurable]

/-- The cumulative hazard measure of a law on the line. -/
def hazardOf : Measure ℝ := F.withDensity fun x => (F (Ici x))⁻¹

/-- The variance function in the theorem: the integral of 1/(F̄Ḡ)₋ under the cumulative hazard measure of F. -/
def limitVariance (t : ℝ) : ℝ := ∫ x in Iic t, (F.real (Ici x)*G.real (Ici (x : EReal)))⁻¹ ∂hazardOf F

theorem record_eq_true (c : EReal) (x : ℝ) (h : (x : EReal) ≤ c) : record (c,(x : EReal)) =
    (x,true) := by
  rw [record]
  exact (ite_eq_left h).trans (by rw [EReal.toReal_coe])

theorem record_eq (c : EReal) (x : ℝ) (h : ¬(x : EReal) ≤ c) : record (c,(x : EReal)) =
    (c.toReal,false) := by
  rw [record]
  exact ite_eq_right h

theorem le_fst_record_iff {c : EReal} (hc : c ≠ ⊥) (x t : ℝ) : t ≤ (record (c,(x : EReal))).1 ↔ t ≤
    x ∧ (t : EReal) ≤ c := by
  by_cases h : (x : EReal) ≤ c
  · rw [record_eq_true c x h]
    exact ⟨fun h' => ⟨h',(EReal.coe_le_coe_iff.mpr h').trans h⟩,fun h' => h'.1⟩
  · rw [record_eq c x h]
    have hc' : c ≠ ⊤ := fun h' => h (h' ▸ le_top)
    have h₁ : ((c.toReal : ℝ) : EReal) = c := EReal.coe_toReal hc' hc
    have h₂ := not_le.mp h
    rw [← h₁] at h₂ ⊢
    rw [EReal.toReal_coe,EReal.coe_le_coe_iff]
    exact ⟨fun h' => ⟨h'.trans (EReal.coe_lt_coe_iff.mp h₂).le,h'⟩,fun h' => h'.2⟩

variable {F G}

omit [IsProbabilityMeasure G] in
theorem ne_bot {a : ℝ} (hG : G (Iio (a : EReal)) = 0) : ∀ᵐ c ∂G, c ≠ ⊥ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG] with c hc h
  exact hc (h ▸ EReal.bot_lt_coe a)

/-- The probability to be at risk is the product of the two survival probabilities. -/
theorem survival_eq {a : ℝ} (hG : G (Iio (a : EReal)) = 0) (t : ℝ) : survival (observed F G) t =
    F.real (Ici t)*G.real (Ici (t : EReal)) := by
  have hs : MeasurableSet {z : ℝ × Bool | t ≤ z.1} := measurable_fst measurableSet_Ici
  have h₁ : observed F G {z | t ≤ z.1} = F (Ici t)*G (Ici (t : EReal)) := by
    rw [← lintegral_indicator_one hs,lintegral_observed F G (measurable_one.indicator hs)]
    have h₂ (x : ℝ) : ∫⁻ c, {z : ℝ × Bool | t ≤ z.1}.indicator 1 (record (c,(x : EReal))) ∂G = (Ici t).indicator (fun _ => G (Ici (t : EReal))) x := by
      have h₃ : ∀ᵐ c ∂G, {z : ℝ × Bool | t ≤ z.1}.indicator (1 : ℝ × Bool → ℝ≥0∞) (record (c,(x : EReal))) = (Ici t).indicator (fun _ => (Ici (t : EReal)).indicator (1 : EReal → ℝ≥0∞) c) x := (ne_bot hG).mono fun c hc => by
        by_cases h₄ : t ≤ x
        · rw [indicator_of_mem (s := Ici t) h₄]
          by_cases h₅ : (t : EReal) ≤ c
          · rw [indicator_of_mem (s := Ici (t : EReal)) h₅,
              indicator_of_mem (s := {z : ℝ × Bool | t ≤ z.1})
                ((le_fst_record_iff hc x t).mpr ⟨h₄,h₅⟩)]
            rfl
          · rw [indicator_of_notMem (s := Ici (t : EReal)) h₅,
              indicator_of_notMem (s := {z : ℝ × Bool | t ≤ z.1}) fun h => h₅
                ((le_fst_record_iff hc x t).mp h).2]
        · rw [indicator_of_notMem (s := Ici t) h₄,
            indicator_of_notMem (s := {z : ℝ × Bool | t ≤ z.1}) fun h => h₄
              ((le_fst_record_iff hc x t).mp h).1]
      rw [lintegral_congr_ae h₃]
      by_cases h₄ : t ≤ x
      · simp only [indicator_of_mem (s := Ici t) h₄]
        exact lintegral_indicator_one measurableSet_Ici
      · simp only [indicator_of_notMem (s := Ici t) h₄,lintegral_zero]
    simp only [h₂]
    rw [lintegral_indicator_const measurableSet_Ici,mul_comm]
  rw [survival,Measure.real,h₁,ENNReal.toReal_mul]
  rfl

/-- The variance function of the data is the variance function of the theorem. -/
theorem variance_eq_limitVariance {a : ℝ} (hG : G (Iio (a : EReal)) = 0) (t : ℝ) :
    SurvivalData.variance (observed F G) t = limitVariance F G t := by
  have hS : Measurable (survival (observed F G)) := (survival_antitone _).measurable
  have hF : Measurable fun x : ℝ => F (Ici x) := (show Antitone fun x : ℝ => F (Ici x) from fun _ _ h => measure_mono (Ici_subset_Ici.mpr h)).measurable
  have hE := measurableSet_failure t
  have m₁ : Measurable fun z : ℝ × Bool => (survival (observed F G) z.1^2)⁻¹ := ((hS.comp measurable_fst).pow_const 2).inv
  have m₂ : Measurable fun x : ℝ => (survival (observed F G) x)⁻¹ := hS.inv
  rw [SurvivalData.variance,limitVariance]
  simp only [← survival_eq hG]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => indicator_nonneg (fun _ _ => by positivity) z) (m₁.indicator hE).aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae (f := fun x => (survival (observed F G) x)⁻¹) (ae_of_all _ fun x => inv_nonneg.mpr measureReal_nonneg) m₂.aestronglyMeasurable]
  congr 1
  have hF' : Measurable fun x : ℝ => (F (Ici x))⁻¹ := hF.inv
  have e₀ : ∫⁻ x in Iic t, ENNReal.ofReal (survival (observed F G) x)⁻¹ ∂hazardOf F = ∫⁻ x in Iic t, (F (Ici x))⁻¹*ENNReal.ofReal (survival (observed F G) x)⁻¹ ∂F := setLIntegral_withDensity_eq_setLIntegral_mul F hF' m₂.ennreal_ofReal measurableSet_Iic
  rw [lintegral_observed F G (m₁.indicator hE).ennreal_ofReal,e₀,← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun x => ?_
  have h₁ (c : EReal) : ENNReal.ofReal ({z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}.indicator (fun z => (survival (observed F G) z.1^2)⁻¹) (record (c,(x : EReal)))) = (Iic t).indicator (fun x => ENNReal.ofReal (survival (observed F G) x^2)⁻¹*(Ici (x : EReal)).indicator (1 : EReal → ℝ≥0∞) c) x := by
    by_cases h₂ : (x : EReal) ≤ c
    · rw [record_eq_true c x h₂]
      by_cases h₃ : x ≤ t
      · rw [indicator_of_mem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) (a := (x,true)) ⟨rfl,h₃⟩,indicator_of_mem (s := Iic t) h₃,indicator_of_mem (s := Ici (x : EReal)) h₂,Pi.one_apply,mul_one]
      · rw [indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) (a := (x,true)) fun h => h₃ h.2,indicator_of_notMem (s := Iic t) h₃,ENNReal.ofReal_zero]
    · rw [record_eq c x h₂,
        indicator_of_notMem (s := {z : ℝ × Bool | z.2 = true ∧ z.1 ≤ t}) (a := (c.toReal,false))
          fun h => Bool.false_ne_true h.1,ENNReal.ofReal_zero]
      by_cases h₃ : x ≤ t
      · rw [indicator_of_mem (s := Iic t) h₃,indicator_of_notMem (s := Ici (x : EReal)) h₂,mul_zero]
      · rw [indicator_of_notMem (s := Iic t) h₃]
  simp only [h₁]
  by_cases h₃ : x ≤ t
  · simp only [indicator_of_mem (s := Iic t) h₃]
    rw [lintegral_const_mul (ENNReal.ofReal (survival (observed F G) x^2)⁻¹)
        (measurable_one.indicator measurableSet_Ici),lintegral_indicator_one
          measurableSet_Ici,survival_eq hG]
    have e₁ : F (Ici x) = ENNReal.ofReal (F.real (Ici x)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have e₂ : G (Ici (x : EReal)) = ENNReal.ofReal (G.real (Ici (x : EReal))) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [e₁,e₂]
    have p₁ : 0 ≤ F.real (Ici x) := measureReal_nonneg
    have p₂ : 0 ≤ G.real (Ici (x : EReal)) := measureReal_nonneg
    generalize F.real (Ici x) = u at *
    generalize G.real (Ici (x : EReal)) = v at *
    rcases p₁.eq_or_lt with rfl | hu
    · simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,inv_zero,ENNReal.ofReal_zero,mul_zero]
    · rw [← ENNReal.ofReal_inv_of_pos hu,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rcases p₂.eq_or_lt with rfl | hv
      · simp only [mul_zero,inv_zero]
      · field_simp
  · simp only [indicator_of_notMem (s := Iic t) h₃,lintegral_zero]

omit [IsProbabilityMeasure G] in
theorem ae_le_observed_fst {a : ℝ} (hF : F (Iio a) = 0) (hG : G (Iio (a : EReal)) = 0) :
    ∀ᵐ z ∂observed F G, a ≤ z.1 := by
  have hs : MeasurableSet {z : ℝ × Bool | a ≤ z.1} := measurable_fst measurableSet_Ici
  refine (ae_map_iff measurable_observe.aemeasurable hs).mpr ((Measure.ae_prod_iff_ae_ae (measurable_observe hs)).mpr ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG,ne_bot hG] with c hc hc'
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hF] with x hx
  exact (le_fst_record_iff hc' x a).mpr ⟨not_lt.mp hx,not_lt.mp hc⟩

omit [IsProbabilityMeasure F] [IsProbabilityMeasure G] in
theorem measure_observed_eq_zero (hF : ∀ x, F {x} = 0) (x : ℝ) :
    observed F G {z | z.2 = true ∧ z.1 = x} = 0 := by
  have hs : MeasurableSet {z : ℝ × Bool | z.2 = true ∧ z.1 = x} := (measurable_snd (measurableSet_singleton true)).inter (measurable_fst (measurableSet_singleton x))
  rw [observed,Measure.map_apply measurable_observe hs]
  refine measure_mono_null (fun p hp => ?_) (Measure.quasiMeasurePreserving_snd.preimage_null (μb := F) (μa := G.prod F) (hF x))
  have hp' : (record (p.1,(p.2 : EReal))).2 = true ∧ (record (p.1,(p.2 : EReal))).1 = x := hp
  by_cases h : (p.2 : EReal) ≤ p.1
  · rw [record_eq_true _ _ h] at hp'
    exact hp'.2
  · rw [record_eq _ _ h] at hp'
    exact absurd hp'.1 Bool.false_ne_true

/-- The prior law of the points of the cumulative hazard function. -/
def priorLaw (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) : Measure (Measure (ℝ × ℝ)) := processLaw noTimes noLaws (α ⊗ₘ sizeKernel q)

instance (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) : IsProbabilityMeasure (priorLaw α q) :=
    isProbabilityMeasure_processLaw _ _ _

variable {α : Measure ℝ} [SigmaFinite α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A C β κ : ℝ}

/-- The law `posteriorLaw` is a version of the posterior law for n observations. -/
theorem isPosterior [NullSingletonClass α] (hq : Measurable (Function.uncurry q)) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (hG : G {⊥} = 0) (hG' : G {⊤} = 0 ∨ ∀ᵐ N ∂priorLaw α q, lifetime N {⊤} = 0) (n : ℕ) :
    ∃ (Q : Kernel (Fin n → ℝ × Bool) (Measure (ℝ × ℝ))) (_ : IsMarkovKernel Q), IsPosterior (priorLaw α q) (censored (Measure.pi fun _ : Fin n => G)) Q ∧ ∀ d, Q d = posteriorLaw α q d := by
  have := sigmaFinite_sizeKernel hq
  have := sigmaFinite_intensity α hq
  refine exists_hazard_conjugacy noLaws (fun e => e.elim) (fun t => Set.toFinite _)
      (fun t => by rw [chance_eq α hq]; exact hf t) (fun e => e.elim)
        (ae_sizeKernel_unit_mem_Icc hq) 0 (Measure.pi fun _ : Fin n => G) ?_
  refine ae_all_iff.mpr fun i => ?_
  have h₁ : ∀ᵐ c ∂G, c ≠ ⊥ ∧ (c = ⊤ → ∀ᵐ N ∂priorLaw α q, lifetime N {⊤} = 0) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG,hG'.elim (fun h => (measure_eq_zero_iff_ae_notMem.mp h).mono fun c hc => (fun h' => absurd h' hc : c = ⊤ → ∀ᵐ N ∂priorLaw α q, lifetime N {⊤} = 0)) fun h => ae_of_all _ fun _ _ => h] with c h₂ h₃
    exact ⟨h₂,h₃⟩
  exact (measurePreserving_eval (fun _ : Fin n => G) i).quasiMeasurePreserving.ae h₁

/-- GV (2017), Theorem 13.23, p. 417. For almost every data sequence, the posterior law of √n(H-E[H|D]) converges weakly to the law of B∘U₀, the posterior mean differs from the Nelson–Aalen estimator by a term of order n^(-β) uniformly in time, and for β > 1/2 the posterior law of √n(H-Ĥ) has the same weak limit. The posterior law is the law `posteriorLaw`. By `isPosterior`, it is a version of the posterior law if α has no atoms and if, in addition, the censoring times or the survival times under the prior are finite almost surely. The conditions of the book on the function q imply the condition `near` of `SmoothConditions`, by `SmoothPrior.near_uniform`. The set of times is an interval [a,b], and the convergence is in the space of bounded functions with the uniform norm. -/
theorem bernstein_von_mises (h : SmoothConditions α q q₀ a b l A C β κ) (hab : a ≤ b) (hF : ∀ x, F {x} = 0) (hFa : F (Iio a) = 0) (hGa : G (Iio (a : EReal)) = 0) (hFb : F (Ici b) ≠ 0) (hGb : G (Ici (b : EReal)) ≠ 0) :
    ∃ L : Measure (LInf (Icc a b)), IsLimit (limitVariance F G) a b L ∧ ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => observed F G,
      WeakConv (fun n => posteriorLaw α q fun i : Fin n => ω i) (fun n => centered α q a b fun i : Fin n => ω i) atTop L ∧
      (∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b, |posteriorMean α q (fun i : Fin n => ω i) t-nelsonAalen (fun i : Fin n => ω i) t| ≤ M*(n : ℝ)^(-β)) ∧
      (1/2 < β → WeakConv (fun n => posteriorLaw α q fun i : Fin n => ω i) (fun n => centeredEstimator a b fun i : Fin n => ω i) atTop L) := by
  have hb : 0 < survival (observed F G) b := by
    rw [survival_eq hGa]
    exact mul_pos (ENNReal.toReal_pos hFb (measure_ne_top _ _)) (ENNReal.toReal_pos hGb (measure_ne_top _ _))
  have hU : ContinuousOn (limitVariance F G) (Icc a b) :=
      (stoppedVariance_continuous hb (measure_observed_eq_zero hF)).continuousOn.congr fun t ht
        => by rw [stoppedVariance_eq _ ht.2,variance_eq_limitVariance hGa]
  have h₁ := typical (ae_le_observed_fst hFa hGa) (measure_observed_eq_zero hF) hb
  rw [show SurvivalData.variance (observed F G) =
      limitVariance F G from funext (variance_eq_limitVariance hGa)] at h₁
  obtain ⟨ω₀,hω₀⟩ := h₁.exists
  obtain ⟨L,hL,-⟩ := h.centered_limit hab hω₀ hU
  refine ⟨L,hL,h₁.mono fun ω hω => ?_⟩
  obtain ⟨L',hL',hw⟩ := h.centered_limit hab hω hU
  rw [hL'.unique hL] at hw
  have := hL.probability
  obtain ⟨M,-,hM⟩ := h.exists_eventually_abs_posteriorMean_le_rpow hab hω
  exact ⟨hw,⟨M,hM⟩,fun hβ => h.weakConv_posteriorLaw hab hω hβ hw⟩

/-- The function q of a beta process, for a function c. If the measure α has no atoms, then
s⁻¹q(x,s) ds α(dx) is the intensity of the beta process with the parameters c and α, by
`priorLaw_eq_betaProcess`. -/
def betaFunction (c : ℝ → ℝ) (x s : ℝ) : ℝ := c x*(1-s)^(c x-1)

theorem beta_near_le {c s A : ℝ} (hc : 0 < c) (hA : c ≤ A) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |c*(1-s)^(c-1)-c| ≤ A*(1+A)*s^(1 : ℝ)*(1-s)^(-(1 : ℝ)) := by
  have p₁ := sub_pos.mpr hs.2
  have hA₀ := hc.trans_le hA
  rw [Real.rpow_one,Real.rpow_neg_one,show c*(1-s)^(c-1)-c = c*((1-s)^(c-1)-1) by ring,abs_mul,abs_of_pos hc]
  have h₁ : |(1-s)^(c-1)-1| ≤ (1+A)*s*(1-s)⁻¹ := by
    have h₂ : 1 ≤ (1-s)⁻¹ := (one_le_inv₀ p₁).mpr (by linarith [hs.1])
    have h₃ : (1-s)^(c-1) ≤ (1-s)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge p₁ (by linarith [hs.1]) (by linarith)
    have h₄ : (1-s)⁻¹-1 = s*(1-s)⁻¹ := by field_simp; ring
    have h₅ : 1-(1+A)*s ≤ (1-s)^(c-1) := by
      have h₆ : (1-s)^(1+A) ≤ (1-s)^(c-1) := Real.rpow_le_rpow_of_exponent_ge p₁ (by linarith [hs.1]) (by linarith)
      have h₇ := one_add_mul_self_le_rpow_one_add (s := -s) (by linarith [hs.2]) (p := 1+A) (by linarith)
      rw [← sub_eq_add_neg] at h₇
      linarith
    have h₈ : (1+A)*s*1 ≤ (1+A)*s*(1-s)⁻¹ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by linarith) hs.1.le)
    have h₉ : 0 ≤ A*(s*(1-s)⁻¹) := mul_nonneg hA₀.le (mul_nonneg hs.1.le (inv_nonneg.mpr p₁.le))
    rw [abs_le]
    constructor <;> nlinarith
  calc _ ≤ A*((1+A)*s*(1-s)⁻¹) := mul_le_mul hA h₁ (abs_nonneg _) hA₀.le
    _ = _ := by ring

/-- GV (2017), Example 13.26, p. 418: beta processes satisfy the conditions of the theorem with β =
1. The function c is measurable, positive, and between two positive constants on the interval. The
  measure α is finite up to every time. If α has no atoms, the prior is the beta process, by
  `priorLaw_eq_betaProcess`. -/
theorem smoothConditions_betaFunction {c : ℝ → ℝ} (hc : Measurable c) (hc₀ : ∀ x, 0 < c x)
    (hab : a ≤ b) (hl : 0 < l) (hcl : ∀ x ∈ Icc a b, l ≤ c x) (hcA : ∀ x ∈ Icc a b, c x ≤ A)
      (hα : α (Iio a) = 0) (hα' : ∀ t, α (Iic t) ≠ ⊤) :
    SmoothConditions α (betaFunction c) c a b l A (A*(1+A)) 1 1 := by
  have hA : 0 < A := hl.trans_le ((hcl a ⟨le_rfl,hab⟩).trans (hcA a ⟨le_rfl,hab⟩))
  have hq : Measurable (Function.uncurry (betaFunction c)) := (hc.comp measurable_fst).mul ((measurable_const.sub measurable_snd).pow ((hc.comp measurable_fst).sub_const 1))
  refine ⟨hq,fun x s hs => mul_nonneg (hc₀ x).le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),hα,
      fun t => ?_,hα' b,hl,hcl,hcA,by positivity,one_pos,le_rfl,zero_le_one,fun x hx =>
                                        ⟨hq.comp measurable_prodMk_left,
                                          fun s hs => beta_near_le (hc₀ x) (hcA x hx) hs⟩⟩
  have h₁ : cumulative (α ⊗ₘ sizeKernel (betaFunction c)) t = α (Iic t) := by
    have m₁ : Measurable ({z : ℝ × ℝ | z.1 ≤ t}.indicator size) := measurable_size.indicator (measurableSet_upto t)
    rw [cumulative,through,lintegral_intensity α hq m₁,← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ≤ t
    · rw [indicator_of_mem (s := Iic t) hx,Pi.one_apply]
      have h₂ (s : ℝ) : density (betaFunction c) (x,s)*{z : ℝ × ℝ | z.1 ≤ t}.indicator size (x,s) = (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (c x)*ENNReal.ofReal (s^((1 : ℝ)-1)*(1-s)^(c x-1))) s := by
        rw [indicator_of_mem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx,density,sizeDensity]
        by_cases hs : s ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hs,indicator_of_mem hs,size,← ENNReal.ofReal_mul' hs.1.le,← ENNReal.ofReal_mul (hc₀ x).le,sub_self,Real.rpow_zero,one_mul,betaFunction]
          congr 1
          field_simp [hs.1.ne']
        · rw [indicator_of_notMem hs,indicator_of_notMem hs,zero_mul]
      simp only [h₂]
      rw [lintegral_indicator measurableSet_Ioo,lintegral_const_mul (ENNReal.ofReal (c x)) (measurable_beta 1 (c x)).ennreal_ofReal,lintegral_beta one_pos (hc₀ x),beta_one (hc₀ x),← ENNReal.ofReal_mul (hc₀ x).le,mul_one_div_cancel (hc₀ x).ne',ENNReal.ofReal_one]
    · rw [indicator_of_notMem (s := Iic t) hx]
      refine (lintegral_congr fun s => ?_).trans lintegral_zero
      rw [indicator_of_notMem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx,mul_zero]
  rw [h₁]
  exact hα' t

/-- The prior law for the function `betaFunction c` and a measure α without atoms is the law of the beta process with the parameters c and α. -/
theorem priorLaw_eq_betaProcess [NullSingletonClass α] (c : ℝ → ℝ) : priorLaw α (betaFunction c) =
    BetaProcess.betaProcess c α := by
  have h₀ : BetaProcess.atoms α = ∅ := eq_empty_of_forall_notMem fun x hx => hx (measure_singleton x)
  have h₁ : BetaProcess.smooth α = α := by rw [BetaProcess.smooth,h₀,compl_empty,Measure.restrict_univ]
  have h₂ : sizeKernel (betaFunction c) = BetaMarks.betaKernel c := by
    rw [sizeKernel,BetaMarks.betaKernel]
    congr 1
    funext x s
    rw [density,sizeDensity,BetaMarks.betaDensity,BetaMarks.kernelDensity]
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul' (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)),betaFunction,zero_sub,Real.rpow_neg_one]
      congr 1
      ring
    · rw [indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]
  have h₃ : α ⊗ₘ sizeKernel (betaFunction c) = BetaProcess.smooth α ⊗ₘ BetaMarks.betaKernel c := by rw [h₁,h₂]
  exact (CoxFormulas.process_congr noTimes (funext fun e => e.elim) h₃).trans
      (BetaProcess.process_reindex_eq (fun e => e.elim) (h₀ ▸ range_eq_empty noTimes)
        (fun x => BetaProcess.atomMark c α x) _)

end NonparametricBayes.HazardTheorem
end

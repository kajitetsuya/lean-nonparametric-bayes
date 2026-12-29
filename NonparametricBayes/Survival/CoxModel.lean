/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardTheorem
import NonparametricBayes.Survival.CoxAlmost
import NonparametricBayes.Survival.PowerSurvival

/-! # The proportional hazard model for the observations
GV (2017), Theorem 13.36, p. 427. The covariate Z and the censoring time C have any joint law M. Given Z and C, the survival time X has the hazard measure exp⟨β₀,Z⟩H₀, where H₀ is the hazard measure of a law F without atoms, so X and C are conditionally independent given Z. The observation is (min(X,C),1{X≤C},Z). The law of the observations satisfies the conditions `CoxData.Model`, and the limits in the theorem are the integrals under H₀ in the book.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxModel
open PowerSurvival CoxData CoxTypical CoxAlmost RandomCensoring
open HazardTheorem (hazardOf record_eq_true record_eq le_fst_record_iff)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable (M : Measure (E × EReal)) [IsProbabilityMeasure M] (F : Measure ℝ) [IsProbabilityMeasure F] [NullSingletonClass F] (β₀ : E)

/-- The multiplier of the hazard measure. -/
def multiplier (w : E × EReal) : ℝ := Real.exp (inner ℝ β₀ w.1)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem multiplier_pos (w : E × EReal) : 0 < multiplier β₀ w := Real.exp_pos _

omit [SecondCountableTopology E] in
theorem measurable_multiplier : Measurable (multiplier β₀) := Real.measurable_exp.comp ((measurable_inner β₀).comp measurable_fst)

omit [SecondCountableTopology E] [NullSingletonClass F] in
theorem measurable_powerDensity : Measurable (Function.uncurry fun (w : E × EReal) (x : ℝ) => ENNReal.ofReal (multiplier β₀ w*tail F x^(multiplier β₀ w-1))) := by
  have h₁ : Measurable fun p : (E × EReal) × ℝ => multiplier β₀ p.1 := (measurable_multiplier β₀).comp measurable_fst
  exact (h₁.mul ((measurable_tail.comp measurable_snd).pow (h₁.sub_const 1))).ennreal_ofReal

/-- The conditional law of the survival time given the covariate and the censoring time. -/
def lifeKernel : Kernel (E × EReal) ℝ := (Kernel.const _ F).withDensity fun w x => ENNReal.ofReal (multiplier β₀ w*tail F x^(multiplier β₀ w-1))

omit [SecondCountableTopology E] [NullSingletonClass F] in
theorem lifeKernel_apply (w : E × EReal) : lifeKernel F β₀ w = powerLaw F (multiplier β₀ w) := by
  rw [lifeKernel,Kernel.withDensity_apply _ (measurable_powerDensity F β₀),Kernel.const_apply]
  rfl

instance : IsMarkovKernel (lifeKernel F β₀) :=
    ⟨fun w => by rw [lifeKernel_apply]; exact isProbabilityMeasure_powerLaw (multiplier_pos β₀ w)⟩

/-- The observation for the covariate, the censoring time, and the survival time. -/
def observe (p : (E × EReal) × ℝ) : Obs E := (record (p.1.2,(p.2 : EReal)),p.1.1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem measurable_observe : Measurable (observe (E := E)) := (measurable_record.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_coe_real_ereal.comp measurable_snd))).prodMk (measurable_fst.comp measurable_fst)

/-- The law of one observation in the proportional hazard model. -/
def observationLaw : Measure (Obs E) := (M ⊗ₘ lifeKernel F β₀).map observe

instance : IsProbabilityMeasure (observationLaw M F β₀) := (Measure.isProbabilityMeasure_map_iff measurable_observe.aemeasurable).mpr inferInstance

theorem lintegral_observation {f : Obs E → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂observationLaw M F β₀ = ∫⁻ w, (∫⁻ x, f (observe (w,x)) ∂powerLaw F (multiplier β₀ w)) ∂M := by
  rw [observationLaw,lintegral_map hf measurable_observe,Measure.lintegral_compProd (f := fun p => f (observe p)) (hf.comp measurable_observe)]
  simp only [lifeKernel_apply]

theorem observation_iff {s : Set (Obs E)} (hs : MeasurableSet s) :
    (∀ᵐ z ∂observationLaw M F β₀, z ∈ s) ↔ ∀ᵐ w ∂M, ∀ᵐ x ∂powerLaw F (multiplier β₀ w),
      observe (w,x) ∈ s := by
  have h₁ : (∀ᵐ z ∂observationLaw M F β₀, z ∈ s) ↔ ∀ᵐ p ∂(M ⊗ₘ lifeKernel F β₀), observe p ∈ s := ae_map_iff measurable_observe.aemeasurable hs
  rw [h₁,Measure.ae_compProd_iff (measurable_observe hs)]
  simp only [lifeKernel_apply]

variable {M F β₀}

omit [IsProbabilityMeasure M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem not_bot {a : ℝ} (h : ∀ᵐ w ∂M, (a : EReal) ≤ w.2) : ∀ᵐ w ∂M, w.2 ≠ ⊥ := h.mono fun w hw h' => by
  rw [h'] at hw
  exact absurd (hw.trans_lt (EReal.bot_lt_coe a)) (lt_irrefl _)

/-- The number of failures is compensated by the integrated hazard of the observations at risk. -/
theorem lintegral_observationLaw_eq_lintegral_hazardOf {a : ℝ} (ha : ∀ᵐ w ∂M, (a : EReal) ≤ w.2)
    {g : ℝ × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, {z : Obs E | z.1.2 = true}.indicator (fun z => g (z.1.1,z.2)) z ∂observationLaw M F β₀ = ∫⁻ x, (∫⁻ z, {z : Obs E | x ≤ z.1.1}.indicator (fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*g (x,z.2)) z ∂observationLaw M F β₀) ∂hazardOf F := by
  have m₁ : Measurable fun z : Obs E => g (z.1.1,z.2) := hg.comp (measurable_time.prodMk measurable_snd)
  have mₑ : Measurable fun z : Obs E => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2)) := (Real.measurable_exp.comp ((measurable_inner β₀).comp measurable_snd)).ennreal_ofReal
  have m₂ (x : ℝ) : Measurable ({z : Obs E | x ≤ z.1.1}.indicator fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*g (x,z.2)) := (mₑ.mul (hg.comp (measurable_const.prodMk measurable_snd))).indicator (measurable_time measurableSet_Ici)
  have mc : MeasurableSet {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2} := measurableSet_le (measurable_coe_real_ereal.comp measurable_snd) (measurable_snd.comp measurable_fst)
  let H (p : (E × EReal) × ℝ) : ℝ≥0∞ := {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}.indicator (fun p => ENNReal.ofReal (multiplier β₀ p.1*tail F p.2^multiplier β₀ p.1)*g (p.2,p.1.1)) p
  have mθ : Measurable fun p : (E × EReal) × ℝ => multiplier β₀ p.1 := (measurable_multiplier β₀).comp measurable_fst
  have mH : Measurable H := ((mθ.mul ((measurable_tail.comp measurable_snd).pow mθ)).ennreal_ofReal.mul (hg.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).indicator mc
  have h₁ : ∫⁻ z, {z : Obs E | z.1.2 = true}.indicator (fun z => g (z.1.1,z.2)) z ∂observationLaw M F β₀ = ∫⁻ w, (∫⁻ x, H (w,x) ∂hazardOf F) ∂M := by
    rw [lintegral_observation M F β₀ (m₁.indicator measurableSet_failed)]
    refine lintegral_congr fun w => ?_
    have m₃ : Measurable fun x : ℝ => {z : Obs E | z.1.2 = true}.indicator (fun z => g (z.1.1,z.2)) (observe (w,x)) := (m₁.indicator measurableSet_failed).comp (measurable_observe.comp measurable_prodMk_left)
    refine (lintegral_power (multiplier_pos β₀ w) m₃).trans (lintegral_congr fun x => ?_)
    by_cases h : (x : EReal) ≤ w.2
    · have h₂ : observe (w,x) = ((x,true),w.1) := by rw [observe,record_eq_true _ _ h]
      change _ = {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}.indicator _ (w,x)
      rw [h₂,indicator_of_mem (s := {z : Obs E | z.1.2 = true}) (a := ((x,true),w.1)) rfl,indicator_of_mem (s := {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}) (a := (w,x)) h]
    · have h₂ : observe (w,x) = ((w.2.toReal,false),w.1) := by rw [observe,record_eq _ _ h]
      change _ = {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}.indicator _ (w,x)
      rw [h₂,indicator_of_notMem (s := {z : Obs E | z.1.2 = true}) (a := ((w.2.toReal,false),w.1)) Bool.false_ne_true,indicator_of_notMem (s := {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}) (a := (w,x)) h,mul_zero]
  have h₂ (x : ℝ) : ∫⁻ z, {z : Obs E | x ≤ z.1.1}.indicator (fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*g (x,z.2)) z ∂observationLaw M F β₀ = ∫⁻ w, H (w,x) ∂M := by
    rw [lintegral_observation M F β₀ (m₂ x)]
    refine lintegral_congr_ae ((not_bot ha).mono fun w hw => ?_)
    have hθ := multiplier_pos β₀ w
    by_cases h : (x : EReal) ≤ w.2
    · have h₃ (y : ℝ) : {z : Obs E | x ≤ z.1.1}.indicator (fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*g (x,z.2)) (observe (w,y)) = (Ici x).indicator (fun _ => ENNReal.ofReal (multiplier β₀ w)*g (x,w.1)) y := by
        by_cases hy : x ≤ y
        · rw [indicator_of_mem (s := Ici x) hy,
            indicator_of_mem (s := {z : Obs E | x ≤ z.1.1}) (a := observe (w,y))
              ((le_fst_record_iff hw y x).mpr ⟨hy,h⟩)]
          rfl
        · rw [indicator_of_notMem (s := Ici x) hy,
            indicator_of_notMem (s := {z : Obs E | x ≤ z.1.1}) (a := observe (w,y)) fun h' => hy
              ((le_fst_record_iff hw y x).mp h').1]
      simp only [h₃]
      change _ = {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}.indicator _ (w,x)
      rw [lintegral_indicator_const measurableSet_Ici,measure_powerLaw_Ici_eq hθ,
          indicator_of_mem (s := {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}) (a := (w,x))
            h,ENNReal.ofReal_mul hθ.le]
      ring
    · have h₃ (y : ℝ) :
        {z : Obs E | x ≤ z.1.1}.indicator
          (fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*g (x,z.2)) (observe (w,y)) = 0 :=
            indicator_of_notMem (s := {z : Obs E | x ≤ z.1.1}) (a := observe (w,y))
              (fun h' => h ((le_fst_record_iff hw y x).mp h').2) _
      simp only [h₃,lintegral_zero]
      exact (indicator_of_notMem (s := {p : (E × EReal) × ℝ | (p.2 : EReal) ≤ p.1.2}) (a := (w,x)) h _).symm
  rw [h₁]
  simp only [h₂]
  have : SFinite (hazardOf F) := by unfold hazardOf; infer_instance
  exact lintegral_lintegral_swap mH.aemeasurable

/-- The conditions on the covariates, the censoring times, and the baseline law. -/
structure Design (M : Measure (E × EReal)) (F : Measure ℝ) (a b K : ℝ) : Prop where
  start : F (Iio a) = 0
  lower : ∀ᵐ w ∂M, (a : EReal) ≤ w.2
  upper : ∀ᵐ w ∂M, w.2 ≤ (b : EReal)
  bounded : ∀ᵐ w ∂M, ‖w.1‖ ≤ K
  bound_nonneg : 0 ≤ K
  survive : F (Ici b) ≠ 0
  fail : F (Iio b) ≠ 0
  at_risk : M {w | (b : EReal) ≤ w.2} ≠ 0
  spread : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬∀ᵐ w ∂M, (b : EReal) ≤ w.2 → (inner ℝ v w.1 : ℝ) = c

variable {a b K : ℝ}

omit [IsProbabilityMeasure F] [NullSingletonClass F] in
theorem absolutelyContinuous_powerLaw (θ : ℝ) : powerLaw F θ ≪ F :=
    withDensity_absolutelyContinuous _ _

/-- The mean of a nonnegative function over the observations at risk. -/
theorem risk_lintegral (h : Design M F a b K) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, ‖z‖ ≤ K → 0 ≤ f z ∧ f z ≤ B) (x : ℝ) :
    ∫⁻ z, {z : Obs E | x ≤ z.1.1}.indicator (fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*ENNReal.ofReal (f z.2)) z ∂observationLaw M F β₀ = ENNReal.ofReal (riskLimit (observationLaw M F β₀) β₀ f x) := by
  have hK : ∀ᵐ z ∂observationLaw M F β₀, ‖z.2‖ ≤ K :=
      (observation_iff M F β₀ (s := {z : Obs E | ‖z.2‖ ≤ K})
        (measurable_snd.norm measurableSet_Iic)).mpr
          (h.bounded.mono fun w hw => ae_of_all _ fun _ => hw)
  have m₁ : Measurable (weighted β₀ f) := measurable_weighted hf
  have h₁ : Integrable ({z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ f)) (observationLaw M F β₀) := by
    refine (Integrable.of_bound m₁.aestronglyMeasurable (Real.exp (‖β₀‖*K)*B) (hK.mono fun z hz => ?_)).indicator (measurable_time measurableSet_Ici)
    obtain ⟨k₁,k₂⟩ := hB _ hz
    rw [weighted,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le k₁)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))) k₂ k₁ (Real.exp_pos _).le
  have h₂ : 0 ≤ᵐ[observationLaw M F β₀] {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ f) := hK.mono fun z hz => indicator_apply_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (hB _ hz).1
  rw [riskLimit,ofReal_integral_eq_lintegral_ofReal h₁ h₂]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
  · rw [indicator_of_mem hz,indicator_of_mem hz,weighted,ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,ENNReal.ofReal_zero]

variable (M F β₀) in
/-- The mean multiplier of the observations at risk. -/
abbrev riskTotal (x : ℝ) : ℝ := riskLimit (observationLaw M F β₀) β₀ (fun _ => 1) x

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure M] [NullSingletonClass F] in
theorem riskTotal_nonneg (x : ℝ) : 0 ≤ riskTotal M F β₀ x := integral_nonneg fun _ => indicator_apply_nonneg fun _ => mul_nonneg (Real.exp_pos _).le zero_le_one

/-- The law of the failure times has the density E[exp⟨β₀,Z⟩1{T≥x}] with respect to the hazard measure. -/
theorem map_fst_eq_withDensity_hazardOf (h : Design M F a b K) :
    ((observationLaw M F β₀).restrict {z | z.1.2 = true}).map (fun z => z.1.1) =
      (hazardOf F).withDensity fun x => ENNReal.ofReal (riskTotal M F β₀ x) := by
  have m₀ : Measurable fun x => ENNReal.ofReal (riskTotal M F β₀ x) := (measurable_riskLimit measurable_const).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h₁ :=
      lintegral_observationLaw_eq_lintegral_hazardOf (F := F) (β₀ := β₀) h.lower
        (g := fun p => g p.1) (hg.comp measurable_fst)
  rw [lintegral_map hg measurable_time,← lintegral_indicator measurableSet_failed,h₁,lintegral_withDensity_eq_lintegral_mul _ m₀ hg]
  refine lintegral_congr fun x => ?_
  have h₂ := risk_lintegral (β₀ := β₀) h (f := fun _ => 1) measurable_const (B := 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩) x
  have m₁ : Measurable ({z : Obs E | x ≤ z.1.1}.indicator fun z => ENNReal.ofReal (Real.exp (inner ℝ β₀ z.2))*ENNReal.ofReal 1) := ((Real.measurable_exp.comp ((measurable_inner β₀).comp measurable_snd)).ennreal_ofReal.mul_const _).indicator (measurable_time measurableSet_Ici)
  change _ = ENNReal.ofReal (riskTotal M F β₀ x)*g x
  rw [riskTotal,← h₂,← lintegral_mul_const _ m₁]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
  · rw [indicator_of_mem hz,indicator_of_mem hz,ENNReal.ofReal_one,mul_one]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,zero_mul]

/-- The mean of a function of the failure time is an integral under the hazard measure. -/
theorem failure_integral (h : Design M F a b K) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : ℝ → G} (hψ : StronglyMeasurable ψ) :
    ∫ z, {z : Obs E | z.1.2 = true}.indicator (fun z => ψ z.1.1) z ∂observationLaw M F β₀ = ∫ x, riskTotal M F β₀ x • ψ x ∂hazardOf F := by
  have m₀ : Measurable fun x => ENNReal.ofReal (riskTotal M F β₀ x) := (measurable_riskLimit measurable_const).ennreal_ofReal
  rw [integral_indicator measurableSet_failed,
      ← integral_map (φ := fun z : Obs E => z.1.1) measurable_time.aemeasurable
        hψ.aestronglyMeasurable,map_fst_eq_withDensity_hazardOf
          h,integral_withDensity_eq_integral_toReal_smul m₀
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (riskTotal M F β₀ x)).toReal • ψ x = _
  rw [ENNReal.toReal_ofReal (riskTotal_nonneg x)]

theorem time_mem (h : Design M F a b K) : ∀ᵐ z ∂observationLaw M F β₀, z.1.1 ∈ Icc a b := by
  refine (observation_iff M F β₀ (s := {z : Obs E | z.1.1 ∈ Icc a b})
      (measurable_time measurableSet_Icc)).mpr ?_
  filter_upwards [h.lower,h.upper] with w h₁ h₂
  have h₃ : ∀ᵐ x ∂powerLaw F (multiplier β₀ w), x ∉ Iio a :=
      measure_eq_zero_iff_ae_notMem.mp (absolutelyContinuous_powerLaw _ h.start)
  filter_upwards [h₃] with x hx
  change (record (w.2,(x : EReal))).1 ∈ Icc a b
  by_cases h₄ : (x : EReal) ≤ w.2
  · rw [record_eq_true _ _ h₄]
    exact ⟨not_lt.mp hx,EReal.coe_le_coe_iff.mp (h₄.trans h₂)⟩
  · rw [record_eq _ _ h₄]
    have k₁ : w.2 ≠ ⊥ := fun h' => absurd (h₁.trans_eq h') (not_le.mpr (EReal.bot_lt_coe a))
    have k₂ : w.2 ≠ ⊤ := fun h' => absurd (h'.symm.trans_le h₂) (not_le.mpr (EReal.coe_lt_top b))
    rw [← EReal.coe_toReal k₂ k₁] at h₁ h₂
    exact ⟨EReal.coe_le_coe_iff.mp h₁,EReal.coe_le_coe_iff.mp h₂⟩

omit [NullSingletonClass F] in
theorem tail_pos_of (h : F (Ici b) ≠ 0) : 0 < tail F b := ENNReal.toReal_pos h (measure_ne_top _ _)

omit [NullSingletonClass F] in
theorem tail_lt_one (h : F (Iio b) ≠ 0) : tail F b < 1 := by
  have h₁ : tail F b = 1-F.real (Iio b) := by rw [tail,← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio]
  have h₂ : 0 < F.real (Iio b) := ENNReal.toReal_pos h (measure_ne_top _ _)
  linarith

theorem null_iff {s : Set (Obs E)} (hs : MeasurableSet s) : observationLaw M F β₀ s = 0 ↔ ∀ᵐ w ∂M, powerLaw F (multiplier β₀ w) {x | observe (w,x) ∈ s} = 0 := by
  have h₁ := observation_iff M F β₀ hs.compl
  rw [measure_eq_zero_iff_ae_notMem]
  refine h₁.trans (eventually_congr (ae_of_all _ fun w => ?_))
  exact (measure_eq_zero_iff_ae_notMem (s := {x | observe (w,x) ∈ s})).symm

theorem riskLimit_shift_eq (h : Design M F a b K) {v : E} {B : ℝ}
    (hB : ∀ z, ‖z‖ ≤ K → |(inner ℝ v z : ℝ)| ≤ B) (x : ℝ) :
    riskLimit (observationLaw M F β₀) β₀ (fun z => inner ℝ v z+B) x = riskLimit (observationLaw M F β₀) β₀ (fun z => inner ℝ v z) x+riskTotal M F β₀ x*B := by
  have hK : ∀ᵐ z ∂observationLaw M F β₀, ‖z.2‖ ≤ K :=
      (observation_iff M F β₀ (s := {z : Obs E | ‖z.2‖ ≤ K})
        (measurable_snd.norm measurableSet_Iic)).mpr
          (h.bounded.mono fun w hw => ae_of_all _ fun _ => hw)
  have hi {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, ‖z‖ ≤ K → |f z| ≤ B) : Integrable ({z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ f)) (observationLaw M F β₀) := by
    refine (Integrable.of_bound (measurable_weighted hf).aestronglyMeasurable (Real.exp (‖β₀‖*K)*B) (hK.mono fun z hz => ?_)).indicator (measurable_time measurableSet_Ici)
    rw [weighted,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))) (hB _ hz) (norm_nonneg _) (Real.exp_pos _).le
  have h₁ := hi (measurable_inner v) hB
  have h₂ := (hi (f := fun _ => 1) measurable_const (B := 1) fun _ _ => abs_one.le).mul_const B
  rw [riskTotal,riskLimit,riskLimit,riskLimit,← integral_mul_const,← integral_add h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
  · simp only [indicator_of_mem hz,weighted]
    ring
  · simp only [indicator_of_notMem hz]
    ring

/-- The law of the observations satisfies the conditions for the limit theorems. -/
theorem model (h : Design M F a b K) : Model (observationLaw M F β₀) β₀ a b K := by
  have hK : ∀ᵐ z ∂observationLaw M F β₀, ‖z.2‖ ≤ K :=
      (observation_iff M F β₀ (s := {z : Obs E | ‖z.2‖ ≤ K})
        (measurable_snd.norm measurableSet_Iic)).mpr
          (h.bounded.mono fun w hw => ae_of_all _ fun _ => hw)
  have p₁ (w : E × EReal) : powerLaw F (multiplier β₀ w) (Ici b) ≠ 0 := by
    rw [measure_powerLaw_Ici_eq (multiplier_pos β₀ w)]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (tail_pos_of h.survive) _)).ne'
  have p₂ (w : E × EReal) : powerLaw F (multiplier β₀ w) (Iio b) ≠ 0 := by
    have := isProbabilityMeasure_powerLaw (F := F) (multiplier_pos β₀ w)
    have h₁ : powerLaw F (multiplier β₀ w) (Ici b) < 1 := by
      rw [measure_powerLaw_Ici_eq (multiplier_pos β₀ w),ENNReal.ofReal_lt_one]
      exact Real.rpow_lt_one (tail_nonneg b) (tail_lt_one h.fail) (multiplier_pos β₀ w)
    intro h₂
    have h₃ := prob_compl_eq_one_sub (μ := powerLaw F (multiplier β₀ w)) (measurableSet_Iio (a := b))
    rw [compl_Iio,h₂,tsub_zero] at h₃
    exact h₁.ne h₃
  have hnb := not_bot h.lower
  have hfreq : ∃ᵐ w ∂M, (b : EReal) ≤ w.2 := frequently_ae_iff.mpr h.at_risk
  refine ⟨time_mem h,hK,h.bound_nonneg,fun x => ?_,?_,?_,fun v => ?_,fun v hv c hc => ?_⟩
  · have hs : MeasurableSet {z : Obs E | z.1.2 = true ∧ z.1.1 = x} := measurableSet_failed.inter (measurable_time (measurableSet_singleton x))
    refine (null_iff hs).mpr
        (ae_of_all _ fun w => measure_mono_null (fun y hy => ?_)
          (absolutelyContinuous_powerLaw (multiplier β₀ w) (measure_singleton x)))
    have hy' : (record (w.2,(y : EReal))).2 = true ∧ (record (w.2,(y : EReal))).1 = x := hy
    by_cases h₄ : (y : EReal) ≤ w.2
    · rw [record_eq_true _ _ h₄] at hy'
      exact hy'.2
    · rw [record_eq _ _ h₄] at hy'
      exact absurd hy'.1 Bool.false_ne_true
  · intro h₀
    obtain ⟨w,hw,h₁,h₂⟩ := (hfreq.and_eventually (((null_iff (measurable_time measurableSet_Ici)).mp h₀).and hnb)).exists
    refine p₁ w (measure_mono_null (fun x hx => ?_) h₁)
    exact (le_fst_record_iff h₂ x b).mpr ⟨hx,hw⟩
  · intro h₀
    obtain ⟨w,hw,h₁⟩ := (hfreq.and_eventually ((null_iff measurableSet_failed).mp h₀)).exists
    refine p₂ w (measure_mono_null (fun x hx => ?_) h₁)
    change (record (w.2,(x : EReal))).2 = true
    rw [record_eq_true _ _ ((EReal.coe_le_coe_iff.mpr (le_of_lt hx)).trans hw)]
  · obtain ⟨B,hB⟩ : ∃ B, B = ‖v‖*K := ⟨_,rfl⟩
    have b₁ (z : E) (hz : ‖z‖ ≤ K) : |(inner ℝ v z : ℝ)| ≤ B := hB ▸ inner_le v hz
    let R := observationLaw M F β₀
    let S : ℝ → ℝ := riskLimit R β₀ fun z => inner ℝ v z
    have mS : Measurable S := measurable_riskLimit (measurable_inner v)
    have m₀ : Measurable (riskTotal M F β₀) := measurable_riskLimit measurable_const
    have hS (x : ℝ) : |S x| ≤ riskTotal M F β₀ x*B := by
      have k₁ : 0 ≤ riskLimit R β₀ (fun z => inner ℝ v z+B) x := integral_nonneg_of_ae (hK.mono fun z hz => indicator_apply_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (b₁ _ hz)).1]))
      have k₂ : 0 ≤ riskLimit R β₀ (fun z => inner ℝ (-v) z+B) x := integral_nonneg_of_ae (hK.mono fun z hz => indicator_apply_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (by
        change 0 ≤ (inner ℝ (-v) z.2 : ℝ)+B
        rw [inner_neg_left]
        linarith [(abs_le.mp (b₁ _ hz)).2]))
      rw [riskLimit_shift_eq h b₁] at k₁
      rw [riskLimit_shift_eq h fun z hz => by rw [inner_neg_left,abs_neg]; exact b₁ z hz] at k₂
      have k₃ : riskLimit R β₀ (fun z => inner ℝ (-v) z) x = -S x := by
        change ∫ z, _ ∂R = -∫ z, _ ∂R
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
        · simp only [indicator_of_mem hz,weighted,inner_neg_left,mul_neg]
        · simp only [indicator_of_notMem hz,neg_zero]
      rw [k₃] at k₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have e₀ (x : ℝ) : riskTotal M F β₀ x*(S x/riskTotal M F β₀ x) = S x := by
      by_cases h₀ : riskTotal M F β₀ x = 0
      · have := hS x
        rw [h₀,zero_mul] at this
        rw [h₀,zero_mul,abs_nonpos_iff.mp this]
      · exact mul_div_cancel₀ _ h₀
    have b₂ (x : ℝ) : |S x/riskTotal M F β₀ x| ≤ B := by
      rw [abs_div,abs_of_nonneg (riskTotal_nonneg x)]
      exact div_le_of_le_mul₀ (riskTotal_nonneg x) (hB ▸ mul_nonneg (norm_nonneg _) h.bound_nonneg) ((hS x).trans_eq (mul_comm _ _))
    have m₁ : Measurable fun p : ℝ × E => ENNReal.ofReal (inner ℝ v p.2+B) := (((measurable_inner v).comp measurable_snd).add_const B).ennreal_ofReal
    have m₂ : Measurable fun p : ℝ × E => ENNReal.ofReal (S p.1/riskTotal M F β₀ p.1+B) := (((mS.div m₀).comp measurable_fst).add_const B).ennreal_ofReal
    have c₁ := lintegral_observationLaw_eq_lintegral_hazardOf (F := F) (β₀ := β₀) h.lower m₁
    have c₂ := lintegral_observationLaw_eq_lintegral_hazardOf (F := F) (β₀ := β₀) h.lower m₂
    have c₃ : ∫⁻ z, {z : Obs E | z.1.2 = true}.indicator (fun z => ENNReal.ofReal (inner ℝ v z.2+B)) z ∂R = ∫⁻ z, {z : Obs E | z.1.2 = true}.indicator (fun z => ENNReal.ofReal (S z.1.1/riskTotal M F β₀ z.1.1+B)) z ∂R := by
      refine c₁.trans (Eq.trans (lintegral_congr fun x => ?_) c₂.symm)
      have k₁ := risk_lintegral (β₀ := β₀) h (f := fun z => inner ℝ v z+B) ((measurable_inner v).add_const B) (B := B+B) (fun z hz => ⟨by linarith [(abs_le.mp (b₁ _ hz)).1],by linarith [(abs_le.mp (b₁ _ hz)).2]⟩) x
      have k₂ := risk_lintegral (β₀ := β₀) h (f := fun _ => S x/riskTotal M F β₀ x+B) measurable_const (B := B+B) (fun z hz => ⟨by linarith [(abs_le.mp (b₂ x)).1],by linarith [(abs_le.mp (b₂ x)).2]⟩) x
      refine k₁.trans (Eq.trans (congrArg ENNReal.ofReal ?_) k₂.symm)
      have k₃ : riskLimit R β₀ (fun _ => S x/riskTotal M F β₀ x+B) x = riskTotal M F β₀ x*(S x/riskTotal M F β₀ x+B) := by
        rw [riskTotal,riskLimit,riskLimit,← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
        · simp only [indicator_of_mem hz,weighted,mul_one]
        · simp only [indicator_of_notMem hz,zero_mul]
      rw [k₃,riskLimit_shift_eq h b₁,mul_add,e₀]
    have c₄ {φ : Obs E → ℝ} (hφ : Measurable φ) (hb : ∀ᵐ z ∂R, |φ z| ≤ B) : (∫⁻ z, {z : Obs E | z.1.2 = true}.indicator (fun z => ENNReal.ofReal (φ z+B)) z ∂R).toReal = ∫ z, {z : Obs E | z.1.2 = true}.indicator φ z ∂R+B*R.real {z | z.1.2 = true} := by
      have i₁ : Integrable φ R := Integrable.of_bound hφ.aestronglyMeasurable B hb
      have k₁ : ∫ z, {z : Obs E | z.1.2 = true}.indicator (fun z => φ z+B) z ∂R = (∫⁻ z, {z : Obs E | z.1.2 = true}.indicator (fun z => ENNReal.ofReal (φ z+B)) z ∂R).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (hb.mono fun z hz => indicator_apply_nonneg fun _ => by linarith [(abs_le.mp hz).1]) ((hφ.add_const B).indicator measurableSet_failed).aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ {z : Obs E | z.1.2 = true}
        · simp only [indicator_of_mem hz]
        · simp only [indicator_of_notMem hz,ENNReal.ofReal_zero]
      rw [← k₁,integral_indicator measurableSet_failed,integral_indicator measurableSet_failed,integral_add i₁.integrableOn (integrable_const B),setIntegral_const,smul_eq_mul,mul_comm B]
    have d₁ := c₄ (φ := fun z => inner ℝ v z.2) ((measurable_inner v).comp measurable_snd) (hK.mono fun z hz => b₁ _ hz)
    have d₂ := c₄ (φ := fun z => S z.1.1/riskTotal M F β₀ z.1.1) ((mS.div m₀).comp measurable_time) (ae_of_all _ fun z => b₂ _)
    have d₃ := congrArg ENNReal.toReal c₃
    exact add_right_cancel (d₁.symm.trans (d₃.trans d₂))
  · have hs : MeasurableSet {z : Obs E | b ≤ z.1.1 → (inner ℝ v z.2 : ℝ) = c} := by
      have k₁ : MeasurableSet {z : Obs E | b ≤ z.1.1} := measurable_time measurableSet_Ici
      have k₂ : MeasurableSet {z : Obs E | (inner ℝ v z.2 : ℝ) = c} := ((measurable_inner v).comp measurable_snd) (measurableSet_singleton c)
      convert k₁.compl.union k₂ using 1
      ext z
      exact imp_iff_not_or
    have h₁ := (observation_iff M F β₀ hs).mp hc
    refine h.spread v hv c ?_
    filter_upwards [h₁,hnb] with w hw hb hwb
    by_contra hne
    refine p₁ w (measure_mono_null (fun x hx => ?_) (ae_iff.mp hw))
    exact fun h' => hne (h' ((le_fst_record_iff hb x b).mpr ⟨hx,hwb⟩))

section Limits
variable (h : Design M F a b K)
include h

theorem failLimit_eq {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ) : failLimit (observationLaw M F β₀) φ t = ∫ x in Iic t, riskTotal M F β₀ x*φ x ∂hazardOf F := by
  have h₁ := failure_integral (β₀ := β₀) h (hφ.indicator (measurableSet_Iic (a := t))).stronglyMeasurable
  rw [← integral_indicator measurableSet_Iic]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h₁.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · by_cases hz : z.1.1 ≤ t <;> by_cases hz' : z.1.2 = true <;> simp [atFailure,indicator,hz,hz']
  · by_cases hx : x ≤ t <;> simp [indicator,hx]

/-- The variance function: the integral of 1/E[exp⟨β₀,Z⟩1{T≥x}] under the hazard measure. -/
theorem varianceLimit_eq (t : ℝ) : varianceLimit (observationLaw M F β₀) β₀ t = ∫ x in Iic t,
    (riskTotal M F β₀ x)⁻¹ ∂hazardOf F := by
  have m₀ : Measurable (riskTotal M F β₀) := measurable_riskLimit measurable_const
  rw [varianceLimit,failLimit_eq h (φ := fun x => (riskTotal M F β₀ x^2)⁻¹) (m₀.pow_const 2).inv]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change riskTotal M F β₀ x*(riskTotal M F β₀ x^2)⁻¹ = (riskTotal M F β₀ x)⁻¹
  by_cases hx : riskTotal M F β₀ x = 0
  · rw [hx,zero_mul,inv_zero]
  · field_simp

/-- The function e₀: the integral of E[Z exp⟨β₀,Z⟩1{T≥x}]/E[exp⟨β₀,Z⟩1{T≥x}] under the hazard measure. -/
theorem driftLimit_eq [FiniteDimensional ℝ E] (t : ℝ) : driftLimit (observationLaw M F β₀) β₀ t =
    ∫ x in Iic t, (riskTotal M F β₀ x)⁻¹ • riskVector (observationLaw M F β₀) β₀ x ∂hazardOf F := by
  have m₀ : Measurable (riskTotal M F β₀) := measurable_riskLimit measurable_const
  have m₁ : Measurable fun x => (riskTotal M F β₀ x^2)⁻¹ • riskVector (observationLaw M F β₀) β₀ x := (m₀.pow_const 2).inv.smul measurable_vector
  have h₁ := failure_integral (β₀ := β₀) h (m₁.indicator (measurableSet_Iic (a := t))).stronglyMeasurable
  rw [← integral_indicator measurableSet_Iic]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h₁.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · by_cases hz : z.1.1 ≤ t <;> by_cases hz' : z.1.2 = true <;> simp [indicator,hz,hz']
  · by_cases hx : x ∈ Iic t
    · simp only [indicator_of_mem hx,smul_smul]
      congr 1
      by_cases hx : riskTotal M F β₀ x = 0
      · rw [hx,zero_mul,inv_zero]
      · field_simp
    · simp only [indicator_of_notMem hx,smul_zero]

/-- The efficient information: the integral of the variance of ⟨v,Z⟩ among the observations at risk, times E[exp⟨β₀,Z⟩1{T≥x}], under the hazard measure. -/
theorem informationLimit_eq_integral_hazardOf [FiniteDimensional ℝ E] (v : E) :
    informationLimit (observationLaw M F β₀) β₀ v = ∫ x,
      riskTotal M F β₀ x*riskVariance (observationLaw M F β₀) β₀ v x ∂hazardOf F :=
  failure_integral h (riskVariance_measurable v).stronglyMeasurable

end Limits

end NonparametricBayes.CoxModel
end

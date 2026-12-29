/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.SurvivalStudy
public import NonparametricBayes.Survival.CoxMoments
public import NonparametricBayes.Survival.CoxScore
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # The Cox model with censoring given the covariate
The model of Ning and Castillo, arXiv:2205.12489v3, Section 2.1, with the end of the study at time one. Given the covariate z, the survival time has the hazard rate exp(⟨θ₀,z⟩)l₀, and the censoring time is independent of it. The law of one observation satisfies the conditions Compensated and Design, which the limit theorems use.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.CoxStudy
open HazardScore CoxExpansion CoxMoments

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- The observation of a covariate, a survival time, and a censoring time. -/
def record (p : V × ℝ × ℝ) : ℝ × Bool × V := ((observe p.2).1,(observe p.2).2,p.1)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem measurable_record : Measurable (record (V := V)) :=
  (measurable_fst.comp (measurable_observe.comp measurable_snd)).prodMk ((measurable_snd.comp (measurable_observe.comp measurable_snd)).prodMk measurable_fst)

/-- The law of one observation: Q is the law of the covariate, and F and G are the conditional laws of the survival time and of the censoring time. -/
def law (Q : Measure V) (F G : Kernel V ℝ) : Measure (ℝ × Bool × V) := (Q ⊗ₘ (F ×ₖ G)).map record

variable {Q : Measure V} {F G : Kernel V ℝ} [IsProbabilityMeasure Q] [IsMarkovKernel F] [IsMarkovKernel G] {θ₀ : V} {l₀ : ℝ → ℝ} {c M D : ℝ}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem isProbabilityMeasure_law : IsProbabilityMeasure (law Q F G) :=
    (Measure.isProbabilityMeasure_map_iff measurable_record.aemeasurable).mpr inferInstance

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- An integral with respect to the law is an integral of the integrals for a fixed covariate. -/
theorem lintegral_law {f : ℝ × Bool × V → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂law Q F G = ∫⁻ v, ∫⁻ x, f (x.1,x.2,v) ∂dataLaw (F v) (G v) ∂Q := by
  rw [law,lintegral_map hf measurable_record,Measure.lintegral_compProd (f := fun p => f (record p)) (hf.comp measurable_record)]
  refine lintegral_congr fun v => ?_
  have m : Measurable fun x : ℝ × Bool => f (x.1,x.2,v) := hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  rw [Kernel.prod_apply,dataLaw,lintegral_map m measurable_observe]
  rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem law_apply {s : Set (ℝ × Bool × V)} (hs : MeasurableSet s) : law Q F G s = ∫⁻ v, dataLaw (F v) (G v) {x | (x.1,x.2,v) ∈ s} ∂Q := by
  rw [← lintegral_indicator_one hs,lintegral_law (measurable_one.indicator hs)]
  refine lintegral_congr fun v => ?_
  have m : MeasurableSet {x : ℝ × Bool | (x.1,x.2,v) ∈ s} := (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hs
  rw [← lintegral_indicator_one m]
  rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem ae_law {p : ℝ × Bool × V → Prop} (hp : MeasurableSet {z | p z}) (h : ∀ᵐ v ∂Q, ∀ᵐ x ∂dataLaw (F v) (G v), p (x.1,x.2,v)) : ∀ᵐ z ∂law Q F G, p z := by
  have e : law Q F G {z | p z}ᶜ = 0 := by
    rw [law_apply hp.compl]
    refine (lintegral_congr_ae (g := fun _ => 0) (h.mono fun v hv => ?_)).trans lintegral_zero
    exact hv
  exact e

/-- The conditions of the model. For almost every covariate, the survival time and the censoring time satisfy the conditions of the model without covariates, with the same bounds M and D. -/
structure Model (Q : Measure V) (F G : Kernel V ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (c M D : ℝ) : Prop where
  bound_nonneg : 0 ≤ c
  covariate : ∀ᵐ v ∂Q, ‖v‖ ≤ c
  study : ∀ᵐ v ∂Q, SurvivalStudy.Model (F v) (G v) (fun x => link θ₀ v*l₀ x) M D

omit [IsMarkovKernel F] [IsMarkovKernel G] in
theorem Model.constants (h : Model Q F G θ₀ l₀ c M D) : 0 ≤ M ∧ 0 ≤ D := by
  obtain ⟨v,hv⟩ := h.study.exists
  exact ⟨hv.bound_nonneg,hv.density_nonneg⟩

/-- The failures have the compensator of the Cox model. -/
theorem Model.compensated [BorelSpace V] [SecondCountableTopology V] (h : Model Q F G θ₀ l₀ c M D) (hl : Measurable l₀) : CoxScore.Compensated (law Q F G) HazardPath.unit θ₀ l₀ := by
  intro g hg
  have m₁ : Measurable fun z : ℝ × Bool × V => if z.2.1 = true then g z.2.2 z.1 else 0 :=
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true)) (hg.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)) measurable_const
  have ml : Measurable fun v : V => link θ₀ v := Real.measurable_exp.comp (measurable_const.inner measurable_id)
  have mk : Measurable fun q : (ℝ × Bool × V) × ℝ => {q : (ℝ × Bool × V) × ℝ | q.2 ≤ q.1.1}.indicator (fun q => ENNReal.ofReal (link θ₀ q.1.2.2*l₀ q.2)*g q.1.2.2 q.2) q := by
    have a₁ : Measurable fun q : (ℝ × Bool × V) × ℝ => q.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
    exact (((ml.comp a₁).mul (hl.comp measurable_snd)).ennreal_ofReal.mul (hg.comp (a₁.prodMk measurable_snd))).indicator (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have m₂ : Measurable fun z : ℝ × Bool × V => ∫⁻ x in Iic z.1, ENNReal.ofReal (link θ₀ z.2.2*l₀ x)*g z.2.2 x ∂HazardPath.unit := by
    have e (z : ℝ × Bool × V) : ∫⁻ x in Iic z.1, ENNReal.ofReal (link θ₀ z.2.2*l₀ x)*g z.2.2 x ∂HazardPath.unit = ∫⁻ x, {q : (ℝ × Bool × V) × ℝ | q.2 ≤ q.1.1}.indicator (fun q => ENNReal.ofReal (link θ₀ q.1.2.2*l₀ q.2)*g q.1.2.2 q.2) (z,x) ∂HazardPath.unit := by
      rw [← lintegral_indicator measurableSet_Iic]
      rfl
    simp only [e]
    exact mk.lintegral_prod_right'
  rw [lintegral_law m₁,lintegral_law m₂]
  refine lintegral_congr_ae (h.study.mono fun v hv => ?_)
  exact hv.compensated (g v) (hg.comp (measurable_const.prodMk measurable_id))

/-- The law of one observation satisfies the conditions on the design. -/
theorem Model.design [OpensMeasurableSpace V] (h : Model Q F G θ₀ l₀ c M D) : Design (law Q F G) c (M+D) ((law Q F G).real {z | 1 ≤ z.1}) := by
  obtain ⟨hM,hD⟩ := h.constants
  have := isProbabilityMeasure_law (Q := Q) (F := F) (G := G)
  have ms : MeasurableSet {z : ℝ × Bool × V | 1 ≤ z.1} := measurableSet_le measurable_const measurable_fst
  refine ⟨h.bound_nonneg,?_,?_,add_nonneg hM hD,fun s t hs hst ht => ?_,?_,le_rfl⟩
  · exact ae_law (p := fun z => ‖z.2.2‖ ≤ c) (measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const) (h.covariate.mono fun v hv => ae_of_all _ fun _ => hv)
  · exact ae_law (p := fun z => z.1 ∈ Icc (0 : ℝ) 1) (measurable_fst measurableSet_Icc) (h.study.mono fun v hv => hv.data_support)
  · refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_nonneg hM hD) (sub_nonneg.mpr hst)) ?_
    have mi : MeasurableSet {z : ℝ × Bool × V | z.1 ∈ Ico s t} := measurable_fst measurableSet_Ico
    rw [law_apply mi]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((M+D)*(t-s))) (h.study.mono fun v hv => ?_)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
    change dataLaw (F v) (G v) {x : ℝ × Bool | x.1 ∈ Ico s t} ≤ _
    have mj : MeasurableSet {x : ℝ × Bool | x.1 ∈ Ico s t} := measurable_fst measurableSet_Ico
    rw [dataLaw,Measure.map_apply measurable_observe mj]
    refine (measure_mono (t := (Ico s t ×ˢ univ) ∪ (univ ×ˢ Ico s t)) fun p hp => ?_).trans ((measure_union_le _ _).trans ?_)
    · have hp' : min p.1 p.2 ∈ Ico s t := hp
      rcases min_choice p.1 p.2 with e | e <;> rw [e] at hp'
      · exact Or.inl ⟨hp',mem_univ _⟩
      · exact Or.inr ⟨mem_univ _,hp'⟩
    · rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul,add_mul,ENNReal.ofReal_add (mul_nonneg hM (sub_nonneg.mpr hst)) (mul_nonneg hD (sub_nonneg.mpr hst))]
      exact add_le_add (hv.interval_le ht) (hv.density s t hs hst ht)
  · refine ENNReal.toReal_pos (fun h₀ => ?_) (measure_ne_top _ _)
    rw [law_apply ms] at h₀
    have mr : Measurable fun v => dataLaw (F v) (G v) {x : ℝ × Bool | 1 ≤ x.1} := by
      have e (v : V) : dataLaw (F v) (G v) {x : ℝ × Bool | 1 ≤ x.1} = F v (Ici 1)*G v (Ici 1) := by
        rw [dataLaw,Measure.map_apply measurable_observe (measurableSet_le measurable_const measurable_fst),← Measure.prod_prod]
        congr 1
        ext p
        exact le_min_iff
      simp only [e]
      exact (F.measurable_coe measurableSet_Ici).mul (G.measurable_coe measurableSet_Ici)
    have h₁ := (lintegral_eq_zero_iff mr).mp h₀
    obtain ⟨v,h₂,h₃⟩ := (h₁.and h.study).exists
    have h₄ : 0 < SurvivalStudy.risk (F v) (G v) 1 := h₃.regular.lower_pos.trans_le (h₃.regular.lower 1 ⟨one_pos,le_rfl⟩)
    have h₅ : SurvivalStudy.risk (F v) (G v) 1 = 0 := by
      rw [SurvivalStudy.risk,measureReal_def,show dataLaw (F v) (G v) {x : ℝ × Bool | 1 ≤ x.1} = 0 from h₂,ENNReal.toReal_zero]
    exact h₄.ne' h₅

end NonparametricBayes.CoxStudy
end

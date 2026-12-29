/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardScore
public import NonparametricBayes.Survival.HaarBias
public import NonparametricBayes.Survival.CenteringError

/-! # The survival model with independent censoring on the unit interval
The model (M) of Castillo and van der Pas, arXiv:2005.02889v3, p. 5 of the PDF, with the end of the study at time one. The true hazard rate is bounded, some individuals survive the study, and the censoring law has a mass at the end of the study and a bounded density before it. The continuity of the hazard rate and the lower bounds are not necessary here. The model gives the conditions on the mean number at risk and the compensator of the failures.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.SurvivalStudy
open HazardScore HaarBias HazardPath

/-- The survival law F has the bounded hazard rate l₀ on the unit interval, and the censoring law G has a mass at one and a density bounded by D before one. A mass of G at zero is allowed. -/
structure Model (F G : Measure ℝ) (l₀ : ℝ → ℝ) (M D : ℝ) : Prop where
  survival : IsProbabilityMeasure F
  censoring : IsProbabilityMeasure G
  measurable : Measurable l₀
  nonneg : ∀ x, 0 ≤ l₀ x
  bound_nonneg : 0 ≤ M
  bound : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M
  hazard : HasHazard F (volume.restrict (Ioi 0)) l₀
  survivors : F (Ici 1) ≠ 0
  support : ∀ᵐ c ∂G, c ∈ Icc (0 : ℝ) 1
  density_nonneg : 0 ≤ D
  density : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ 1 → G (Ico s t) ≤ ENNReal.ofReal (D*(t-s))
  mass : G {1} ≠ 0

/-- The mean of the number at risk. -/
def risk (F G : Measure ℝ) (x : ℝ) : ℝ := (dataLaw F G).real {z | x ≤ z.1}

variable {F G : Measure ℝ} {l₀ : ℝ → ℝ} {M D : ℝ}

theorem isProbabilityMeasure_dataLaw [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    IsProbabilityMeasure (dataLaw F G) :=
  (Measure.isProbabilityMeasure_map_iff measurable_observe.aemeasurable).mpr inferInstance

theorem risk_eq [IsProbabilityMeasure F] [IsProbabilityMeasure G] (x : ℝ) : risk F G x = F.real (Ici x)*G.real (Ici x) := by
  have hs : MeasurableSet {z : ℝ × Bool | x ≤ z.1} := measurableSet_le measurable_const measurable_fst
  have e : observe ⁻¹' {z : ℝ × Bool | x ≤ z.1} = Ici x ×ˢ Ici x := by
    ext p
    exact le_min_iff (a := p.1) (b := p.2) (c := x)
  rw [risk,measureReal_def,dataLaw,Measure.map_apply measurable_observe hs,e,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

theorem Model.integrable (h : Model F G l₀ M D) : Integrable l₀ unit := by
  refine Integrable.of_bound (C := M) h.measurable.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]
  exact h.bound x hx

/-- The observed times are in the unit interval. -/
theorem Model.data_support (h : Model F G l₀ M D) : ∀ᵐ z ∂dataLaw F G, z.1 ∈ Icc (0 : ℝ) 1 := by
  have := h.survival
  have := h.censoring
  have h₁ : ∀ᵐ t ∂F, t ∈ Ioi (0 : ℝ) := by
    rw [show F = _ from h.hazard]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hs : MeasurableSet {z : ℝ × Bool | z.1 ∈ Icc (0 : ℝ) 1} := measurable_fst measurableSet_Icc
  rw [dataLaw,ae_map_iff measurable_observe.aemeasurable hs]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,Measure.quasiMeasurePreserving_snd.ae h.support] with p h₂ h₃
  exact ⟨le_min (le_of_lt h₂) h₃.1,(min_le_right _ _).trans h₃.2⟩

/-- The failures in the unit interval have the compensator of the model. -/
theorem Model.compensated (h : Model F G l₀ M D) : Compensated (dataLaw F G) unit l₀ := by
  have := h.survival
  have := h.censoring
  intro g hg
  rw [HazardScore.compensated h.measurable h.hazard g hg]
  refine lintegral_congr_ae ?_
  filter_upwards [h.data_support] with z hz
  have e : ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Iic z.1) = unit.restrict (Iic z.1) := by
    rw [unit,Measure.restrict_restrict measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2,(show x ≤ z.1 from hx.1).trans hz.2⟩,fun hx => ⟨hx.1,hx.2.1⟩⟩
  rw [e]

theorem Model.interval_le (h : Model F G l₀ M D) {s t : ℝ} (ht : t ≤ 1) : F (Ico s t) ≤
    ENNReal.ofReal (M*(t-s)) := by
  have := h.survival
  rw [show F (Ico s t) = ((volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (l₀ x)*F (Ici x)) (Ico s t) from congrArg (fun μ : Measure ℝ => μ (Ico s t)) h.hazard,withDensity_apply _ measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico]
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal M) (measurableSet_Ico.inter measurableSet_Ioi) fun x hx => ?_).trans ?_
  · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (h.bound x ⟨hx.2,hx.1.2.le.trans ht⟩)) prob_le_one).trans_eq (mul_one _)
  · rw [setLIntegral_const,ENNReal.ofReal_mul h.bound_nonneg]
    refine mul_le_mul' le_rfl ((measure_mono inter_subset_left).trans (le_of_eq ?_))
    exact Real.volume_Ico

/-- The mean number at risk is Lipschitz and bounded away from zero on the unit interval. -/
theorem Model.regular (h : Model F G l₀ M D) : Regular (risk F G) (F.real (Ici 1)*G.real {1}) (M+D) := by
  have := h.survival
  have := h.censoring
  have hF : 0 < F.real (Ici 1) := ENNReal.toReal_pos h.survivors (measure_ne_top _ _)
  have hG : 0 < G.real {1} := ENNReal.toReal_pos h.mass (measure_ne_top _ _)
  have anti {μ : Measure ℝ} [IsProbabilityMeasure μ] : Antitone fun x : ℝ => μ.real (Ici x) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have step (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) : |risk F G x-risk F G y| ≤ (M+D)*|x-y| := by
    have s₁ {μ : Measure ℝ} [IsProbabilityMeasure μ] : μ.real (Ici x)-μ.real (Ici y) = μ.real (Ico x y) := by
      rw [← Ici_sdiff_Ici,measureReal_sdiff (Ici_subset_Ici.mpr hxy) measurableSet_Ici]
    have s₂ : F.real (Ico x y) ≤ M*(y-x) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.bound_nonneg (sub_nonneg.mpr hxy))
          (h.interval_le hy)
    have s₃ : G.real (Ico x y) ≤ D*(y-x) := ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.density_nonneg (sub_nonneg.mpr hxy)) (h.density x y hx hxy hy)
    have p₁ : 0 ≤ F.real (Ico x y) := measureReal_nonneg
    have p₂ : 0 ≤ G.real (Ico x y) := measureReal_nonneg
    have p₃ : 0 ≤ F.real (Ici y) := measureReal_nonneg
    have p₄ : 0 ≤ G.real (Ici x) := measureReal_nonneg
    have q₃ : F.real (Ici y) ≤ 1 := measureReal_le_one
    have q₄ : G.real (Ici x) ≤ 1 := measureReal_le_one
    have e : risk F G x-risk F G y = F.real (Ico x y)*G.real (Ici x)+F.real (Ici y)*G.real (Ico x y) := by
      rw [risk_eq,risk_eq,← s₁,← s₁]
      ring
    rw [e,abs_of_nonneg (by positivity),abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [mul_le_of_le_one_right p₁ q₄,mul_le_of_le_one_left p₂ q₃]
  refine ⟨?_,mul_pos hF hG,fun x hx => ?_,fun x => ?_,add_nonneg h.bound_nonneg h.density_nonneg,fun x hx y hy => ?_⟩
  · have e : risk F G = fun x => F.real (Ici x)*G.real (Ici x) := funext risk_eq
    rw [e]
    exact anti.measurable.mul anti.measurable
  · rw [risk_eq]
    refine mul_le_mul (anti hx.2) (measureReal_mono (singleton_subset_iff.mpr hx.2)) measureReal_nonneg measureReal_nonneg
  · have := isProbabilityMeasure_dataLaw (F := F) (G := G)
    rw [risk,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · rcases le_total x y with hxy | hxy
    · exact step x y hx.1 hxy hy.2
    · rw [abs_sub_comm,abs_sub_comm x y]
      exact step y x hy.1 hxy hx.2

end NonparametricBayes.SurvivalStudy
end

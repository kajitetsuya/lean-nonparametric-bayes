/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import NonparametricBayes.PolyaTree.NormLaws

/-! # Laws with proportional hazards
For a law F on the line without atoms, with the survival function S(x) = F[x,∞), the law with the density θS(x)^(θ-1) with respect to F has the survival function S(x)^θ. Its hazard measure is θ times the hazard measure of F. This is the conditional law of the survival time in the Cox model, with θ = exp⟨β,z⟩.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PowerSurvival

variable (F : Measure ℝ)

/-- The survival function. -/
def tail (x : ℝ) : ℝ := F.real (Ici x)

/-- The law with the hazard measure multiplied by θ. -/
def powerLaw (θ : ℝ) : Measure ℝ := F.withDensity fun x => ENNReal.ofReal (θ*tail F x^(θ-1))

variable {F} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem tail_nonneg (x : ℝ) : 0 ≤ tail F x := measureReal_nonneg

theorem tail_le_one (x : ℝ) : tail F x ≤ 1 := measureReal_le_one

theorem tail_antitone : Antitone (tail F) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

theorem measurable_tail : Measurable (tail F) := tail_antitone.measurable

theorem ofReal_tail_eq_measure_Ici (x : ℝ) : ENNReal.ofReal (tail F x) = F (Ici x) :=
    ofReal_measureReal

variable [NullSingletonClass F]

theorem tail_eq (x : ℝ) : tail F x = 1-cdf F x := by
  rw [cdf_eq_real,tail,← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio,measureReal_congr Iio_ae_eq_Iic]

theorem tail_continuous : Continuous (tail F) := by
  have h : Continuous (cdf F) := NonparametricBayes.cdf_continuous fun x => measure_singleton x
  rw [show tail F = fun x => 1-cdf F x from funext tail_eq]
  exact continuous_const.sub h

/-- The survival function takes every value between zero and one. -/
theorem exists_tail_eq {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) : ∃ t, tail F t = u := by
  have l₁ : Tendsto (tail F) atBot (𝓝 1) := by
    have := (tendsto_cdf_atBot F).const_sub 1
    rw [sub_zero] at this
    exact this.congr fun x => (tail_eq x).symm
  have l₂ : Tendsto (tail F) atTop (𝓝 0) := by
    have := (tendsto_cdf_atTop F).const_sub 1
    rw [sub_self] at this
    exact this.congr fun x => (tail_eq x).symm
  obtain ⟨x,hx⟩ := (l₁.eventually (lt_mem_nhds h₁)).exists
  obtain ⟨y,hy⟩ := (l₂.eventually (gt_mem_nhds h₀)).exists
  exact mem_range_of_exists_le_of_exists_ge tail_continuous ⟨y,hy.le⟩ ⟨x,hx.le⟩

/-- The value of the survival function at a draw from F has the uniform law. -/
theorem map_tail_eq_restrict_volume : F.map (tail F) = volume.restrict (Ioc 0 1) := by
  have : IsProbabilityMeasure (F.map (tail F)) := (Measure.isProbabilityMeasure_map_iff measurable_tail.aemeasurable).mpr inferInstance
  have h₁ (u : ℝ) (h₀ : 0 < u) (h₁ : u < 1) : F {x | tail F x ≤ u} = ENNReal.ofReal u := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
    · have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
      obtain ⟨u',hu'⟩ : ∃ u', u' = min (u+ε) ((u+1)/2) := ⟨_,rfl⟩
      have k₁ : u < u' := by rw [hu']; exact lt_min (by linarith) (by linarith)
      have k₂ : u' < 1 := by rw [hu']; exact (min_le_right _ _).trans_lt (by linarith)
      have k₃ : u' ≤ u+ε := by rw [hu']; exact min_le_left _ _
      obtain ⟨t,ht⟩ := exists_tail_eq (F := F) (h₀.trans k₁) k₂
      have k₄ : {x | tail F x ≤ u} ⊆ Ici t := fun x hx => by
        by_contra h
        have := tail_antitone (F := F) (not_le.mp h).le
        have hx' : tail F x ≤ u := hx
        linarith
      refine (measure_mono k₄).trans ?_
      rw [← ofReal_tail_eq_measure_Ici,ht]
      refine (ENNReal.ofReal_le_ofReal k₃).trans_eq ?_
      rw [ENNReal.ofReal_add h₀.le hε'.le,ENNReal.ofReal_coe_nnreal]
    · obtain ⟨t,ht⟩ := exists_tail_eq (F := F) h₀ h₁
      rw [← ht,ofReal_tail_eq_measure_Ici]
      exact measure_mono fun x hx => tail_antitone hx
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]⟩
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply measurable_tail measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  change F {x | tail F x ≤ u} = _
  rcases le_or_gt 1 u with hu | hu
  · have e₁ : {x | tail F x ≤ u} = univ := eq_univ_of_forall fun x => (tail_le_one x).trans hu
    rw [e₁,measure_univ,inter_eq_right.mpr fun x hx => by exact hx.2.trans hu,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]
  rcases le_or_gt u 0 with hu' | hu'
  · have e₁ : Iic u ∩ Ioc 0 1 = ∅ := eq_empty_of_forall_notMem fun x hx => absurd (hx.2.1.trans_le hx.1) (not_lt.mpr hu')
    rw [e₁,measure_empty]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    have k₁ : (0 : ℝ) < min ε (1/2) := lt_min hε' (by norm_num)
    refine (measure_mono (t := {x | tail F x ≤ min ε (1/2)}) fun x hx => (le_trans hx hu').trans k₁.le).trans ?_
    rw [h₁ _ k₁ ((min_le_right _ _).trans_lt (by norm_num)),zero_add]
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_coe_nnreal)
  · have e₁ : Iic u ∩ Ioc 0 1 = Ioc 0 u := ext fun x => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hu.le⟩⟩
    rw [h₁ u hu' hu,e₁,Real.volume_Ioc,sub_zero]

theorem power_integral_eq {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (h₀ : 0 ≤ u) : ∫⁻ x in Ioc 0 u,
    ENNReal.ofReal (θ*x^(θ-1)) = ENNReal.ofReal (u^θ) := by
  have h₁ : IntegrableOn (fun x : ℝ => θ*x^(θ-1)) (Ioc 0 u) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul θ
  rw [← ofReal_integral_eq_lintegral_ofReal h₁ ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => mul_nonneg hθ.le (Real.rpow_nonneg hx.1.le _))),← intervalIntegral.integral_of_le h₀,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hθ.ne',sub_zero,mul_div_cancel₀ _ hθ.ne']

theorem power_below_eq {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    ∫⁻ x in {x | tail F x ≤ u}, ENNReal.ofReal (θ*tail F x^(θ-1)) ∂F = ENNReal.ofReal (u^θ) := by
  have m₁ : Measurable fun x : ℝ => ENNReal.ofReal (θ*x^(θ-1)) := ((measurable_id.pow_const _).const_mul θ).ennreal_ofReal
  have h₂ := setLIntegral_map (μ := F) (g := tail F) (s := Iic u) measurableSet_Iic m₁ measurable_tail
  refine h₂.symm.trans ?_
  rw [map_tail_eq_restrict_volume,Measure.restrict_restrict measurableSet_Iic,
      show Iic u ∩ Ioc 0 1 =
        Ioc 0 u from ext fun x => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans h₁⟩⟩]
  exact power_integral_eq hθ h₀

theorem eventuallyEqSet_ae (t : ℝ) : ({x | tail F x ≤ tail F t} : Set ℝ) =ᵐ[F] Ici t := by
  have h₁ : Ici t ⊆ {x | tail F x ≤ tail F t} := fun x hx => tail_antitone hx
  have h₂ : F {x | tail F x ≤ tail F t} = F (Ici t) := by
    have h₃ : F {x | tail F x ≤ tail F t} =
        volume.restrict (Ioc (0 : ℝ) 1)
          (Iic (tail F t)) := by rw [← map_tail_eq_restrict_volume (F := F),
            Measure.map_apply measurable_tail measurableSet_Iic]; rfl
    rw [h₃,Measure.restrict_apply measurableSet_Iic,
        show Iic (tail F t) ∩ Ioc 0 1 =
          Ioc 0 (tail F t) from ext fun x =>
            ⟨fun h => ⟨h.2.1,h.1⟩,
              fun h => ⟨h.2,h.1,
                h.2.trans (tail_le_one t)⟩⟩,Real.volume_Ioc,sub_zero,ofReal_tail_eq_measure_Ici]
  exact (ae_eq_of_subset_of_measure_ge h₁ h₂.le measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _)).symm

/-- The survival function of the law with proportional hazards. -/
theorem measure_powerLaw_Ici_eq {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : powerLaw F θ (Ici t) =
    ENNReal.ofReal (tail F t^θ) := by
  rw [powerLaw,withDensity_apply _ measurableSet_Ici,← setLIntegral_congr (eventuallyEqSet_ae t)]
  exact power_below_eq hθ (tail_nonneg t) (tail_le_one t)

theorem isProbabilityMeasure_powerLaw {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (powerLaw F θ) := by
  refine ⟨?_⟩
  have h₁ : {x | tail F x ≤ 1} = univ := eq_univ_of_forall fun x => tail_le_one x
  rw [powerLaw,withDensity_apply _ MeasurableSet.univ,← h₁,power_below_eq hθ zero_le_one le_rfl,
      Real.one_rpow,ENNReal.ofReal_one]

theorem tail_pos : ∀ᵐ x ∂F, 0 < tail F x := by
  have h₁ : ∀ᵐ y ∂F.map (tail F), 0 < y := by
    rw [map_tail_eq_restrict_volume]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => hx.1)
  exact ae_of_ae_map measurable_tail.aemeasurable h₁

/-- The integral under the law with proportional hazards is an integral under the hazard measure of F. -/
theorem lintegral_power {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂powerLaw F θ = ∫⁻ x, ENNReal.ofReal (θ*tail F x^θ)*f x ∂F.withDensity fun x => (F (Ici x))⁻¹ := by
  have m₁ : Measurable fun x => ENNReal.ofReal (θ*tail F x^(θ-1)) := ((measurable_tail.pow_const _).const_mul θ).ennreal_ofReal
  have m₂ : Measurable fun x => (F (Ici x))⁻¹ := (show Antitone fun x : ℝ => F (Ici x) from fun _ _ h => measure_mono (Ici_subset_Ici.mpr h)).measurable.inv
  have m₃ : Measurable fun x => ENNReal.ofReal (θ*tail F x^θ)*f x := ((measurable_tail.pow_const _).const_mul θ).ennreal_ofReal.mul hf
  rw [powerLaw,lintegral_withDensity_eq_lintegral_mul _ m₁ hf,lintegral_withDensity_eq_lintegral_mul _ m₂ m₃]
  refine lintegral_congr_ae (tail_pos.mono fun x hx => ?_)
  change ENNReal.ofReal (θ*tail F x^(θ-1))*f x = (F (Ici x))⁻¹*(ENNReal.ofReal (θ*tail F x^θ)*f x)
  rw [← mul_assoc,← ofReal_tail_eq_measure_Ici,← ENNReal.ofReal_inv_of_pos hx,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),Real.rpow_sub_one hx.ne']
  congr 2
  field_simp

end NonparametricBayes.PowerSurvival

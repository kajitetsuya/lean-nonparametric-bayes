/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.LogGaussianLower

/-! # Exponential densities under a change of reference units
GV (2017), Theorem 11.21, pp. 321–322. Bounded true log density
forces finite positive reference mass. Normalization preserves the
same latent exponent. Density radii change in the opposite direction.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {E X : Type*} [MeasurableSpace X] {ν η : Measure X} {F : E → X → ℝ}

theorem measure_univ_pos_and_measure_univ_ne_top {w : X → ℝ} {B : ℝ}
    (hb : ∀ᵐ x ∂ν, -B ≤ w x)
    (hn : (∫⁻ x, ENNReal.ofReal (exp (w x)) ∂ν) = 1) :
    0 < ν univ ∧ ν univ ≠ ∞ := by
  have hu := lintegral_mono_ae (μ := ν) (f := fun _ => ENNReal.ofReal (exp (-B)))
    (g := fun x => ENNReal.ofReal (exp (w x)))
    (hb.mono fun x hx => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hx))
  rw [lintegral_const,hn] at hu
  constructor
  · by_contra! hz
    rw [Measure.measure_univ_eq_zero.mp (le_bot_iff.mp hz)] at hn
    simp at hn
  intro he
  rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'] at hu
  exact ENNReal.one_lt_top.not_ge hu

theorem exists_reference (h : 0 < ν univ) (hf : ν univ ≠ ∞) :
    ∃ (η : Measure X) (Z : ℝ), IsProbabilityMeasure η ∧ 0 < Z ∧ ν = ENNReal.ofReal Z • η := by
  refine ⟨(ν univ)⁻¹ • ν,(ν univ).toReal,⟨?_⟩,ENNReal.toReal_pos h.ne' hf,?_⟩
  · rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h.ne' hf]
  rw [ENNReal.ofReal_toReal hf,smul_smul,ENNReal.mul_inv_cancel h.ne' hf,one_smul]

variable [IsProbabilityMeasure η] {Z : ℝ}

theorem fieldDensity_scale_eq (hZ : 0 < Z) (he : ν = ENNReal.ofReal Z • η)
    (w : E) (hh : Measurable (F w)) {B : ℝ} (hb : ∀ᵐ x ∂η, |F w x| ≤ B) (x : X) :
    Z * fieldDensity ν F w x = fieldDensity η F w x := by
  have hr (y : X) (hy : |F w y| ≤ B) : exp (F w y) ∈ Icc (exp (-B)) (exp B) :=
    ⟨exp_le_exp.mpr (abs_le.mp hy).1,exp_le_exp.mpr (abs_le.mp hy).2⟩
  have hi := Integrable.of_mem_Icc _ _ hh.exp.aemeasurable (hb.mono hr)
  have hl := integral_mono_ae (integrable_const _) hi (hb.mono fun y hy => (hr y hy).1)
  rw [integral_const,probReal_univ,one_smul] at hl
  have h₀ := (exp_pos _).trans_le hl
  rw [fieldDensity,fieldDensity,logPartition,logPartition,he,integral_smul_measure,
    smul_eq_mul,ENNReal.toReal_ofReal hZ.le,exp_sub,exp_sub,exp_log (mul_pos hZ h₀),exp_log h₀]
  field_simp

variable [MeasurableSpace E] [NormedAddCommGroup E]

theorem LogField.scale_law_eq (h : LogField η F) (hZ : 0 < Z) (he : ν = ENNReal.ofReal Z • η)
    (w : E) : exponentialLaw ν (F w) = exponentialLaw η (F w) := by
  obtain ⟨B,hb⟩ := h.2.1 w
  ext A ha
  have hh := fieldDensity_scale_eq (F := F) hZ he w (h.1.comp measurable_prodMk_left) hb
  change ν.withDensity (fun x => ENNReal.ofReal (fieldDensity ν F w x)) A =
    η.withDensity (fun x => ENNReal.ofReal (fieldDensity η F w x)) A
  rw [withDensity_apply _ ha,withDensity_apply _ ha,he,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul hZ.le]
  rw [he] at hh
  exact congrArg ENNReal.ofReal (hh x)

theorem LogField.scale_neighborhood_eq (h : LogField η F) (hZ : 0 < Z)
    (he : ν = ENNReal.ofReal Z • η) (w : E) (d : ℝ) :
    densityNeighborhood ν F w (d/Z) = densityNeighborhood η F w d := by
  have hh (y : E) (x : X) : Z*fieldDensity ν F y x = fieldDensity η F y x := by
    obtain ⟨B,hb⟩ := h.2.1 y
    exact fieldDensity_scale_eq hZ he y (h.1.comp measurable_prodMk_left) hb x
  ext y
  refine forall_congr' fun x => ?_
  rw [le_div_iff₀ hZ,mul_comm,← hh,← hh,← mul_sub,abs_mul,abs_of_pos hZ]

end NonparametricBayes

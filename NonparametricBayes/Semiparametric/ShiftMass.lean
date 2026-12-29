/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RetainedTransform
public import NonparametricBayes.Posterior.Update

/-! # A likelihood-ratio comparison after localization
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF pp. 7–8 and 35–36. The shifted mass uses the original prior and original integration domain. No change-of-variables formula is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

variable {X : Type*} [MeasurableSpace X] {ρ F : Measure X} {w g : X → ℝ≥0∞}
    {f : X → ℝ} {S : Set X} {t c d : ℝ}

/-- The mass of the shifted likelihood on `S` divided by the total mass of the likelihood. -/
def ratioMass (ρ : Measure X) (S : Set X) (g w : X → ℝ≥0∞) :=
  (∫⁻ x in S, g x ∂ρ) / ∫⁻ x, w x ∂ρ

def moment (P : Measure X) (S : Set X) (t : ℝ) (f : X → ℝ) :=
  ∫⁻ x in S, expo t (f x) ∂P

theorem moment_eq (hw : Measurable w) (hf : Measurable f) (hS : MeasurableSet S)
    (hn : (∫⁻ x, w x ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞) :
    moment (weightedUpdate ρ w F) S t f =
      ratioMass ρ S (fun x => w x*expo t (f x)) w := by
  rw [moment,weightedUpdate,ite_eq_left hn,Measure.restrict_smul,lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul ρ hw (show Measurable (fun x => expo t (f x)) from (expo_measurable t).comp hf) hS,
    ratioMass,ENNReal.div_eq_inv_mul]
  rfl

theorem ratioMass_eq (ρ : Measure X) (S : Set X) (g w : X → ℝ≥0∞) (a : ℝ) :
    ratioMass ρ S (fun x => ENNReal.ofReal (exp a)*g x) w =
    ENNReal.ofReal (exp a)*ratioMass ρ S g w := by
  rw [ratioMass,ratioMass,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    div_eq_mul_inv,div_eq_mul_inv,mul_assoc]

theorem ratio_le {h : X → ℝ≥0∞} (he : ∀ᵐ x ∂ρ.restrict S, g x ≤ h x) (w : X → ℝ≥0∞) :
    ratioMass ρ S g w ≤ ratioMass ρ S h w := by
  unfold ratioMass
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul' (lintegral_mono_ae he) le_rfl

def matched (ρ : Measure X) (S : Set X) (w g : X → ℝ≥0∞) (f : X → ℝ) (t c d : ℝ) :=
  ∀ᵐ x ∂ρ.restrict S, ∃ e : ℝ, |e| ≤ d ∧
    w x * expo t (f x) = ENNReal.ofReal (exp (c+e))*g x

theorem moment_bounds (hw : Measurable w) (hf : Measurable f) (hS : MeasurableSet S)
    (hn : (∫⁻ x, w x ∂ρ) ∈ Ioo (0:ℝ≥0∞) ∞) (he : matched ρ S w g f t c d) :
    ENNReal.ofReal (exp (c-d))*ratioMass ρ S g w ≤ moment (weightedUpdate ρ w F) S t f ∧
    moment (weightedUpdate ρ w F) S t f ≤ ENNReal.ofReal (exp (c+d))*ratioMass ρ S g w := by
  rw [moment_eq hw hf hS hn,← ratioMass_eq,← ratioMass_eq]
  constructor
  · refine ratio_le ?_ _
    filter_upwards [he] with x hx
    obtain ⟨e,hd,hh⟩ := hx
    rw [hh]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (by linarith [(abs_le.mp hd).1]))) le_rfl
  refine ratio_le ?_ _
  filter_upwards [he] with x hx
  obtain ⟨e,hd,hh⟩ := hx
  rw [hh]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (by linarith [(abs_le.mp hd).2]))) le_rfl

end NonparametricBayes.FractionalPosterior

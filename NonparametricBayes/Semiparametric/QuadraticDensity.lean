/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RetainedMass

/-! # A Gaussian reference for any localized likelihood shape
GV (2017), Theorem 12.8, (12.6)–(12.9), pp. 371–372. Restore normalization only after comparing the restricted finite measures.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

def factor (s I G : ℝ) :=
  (√(2*π*(var s I:ℝ)))⁻¹ * exp (-(G^2/(2*I)))

/-- The quantity `exp x`, as an extended nonnegative number. -/
def tilt (x : ℝ) := ENNReal.ofReal (exp x)

theorem tilt_pos (x : ℝ) : 0 < tilt x := ENNReal.ofReal_pos.mpr (exp_pos x)

theorem tilt_add (x y : ℝ) : tilt (x+y) = tilt x*tilt y := by
  rw [tilt,tilt,tilt,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem tilt_mono : Monotone tilt := fun _ _ h => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

variable {θ s I G a κ : ℝ} {A : Set ℝ}

theorem var_pos (hs : 0 < s) (hI : 0 < I) : 0 < var s I := by
  change 0 < spread s I^2
  unfold spread
  positivity

theorem factor_pos (hs : 0 < s) (hI : 0 < I) (G : ℝ) : 0 < factor s I G := by
  have hv := var_pos hs hI
  unfold factor
  positivity

theorem gaussianPDF_location_eq (hs : 0 < s) (hI : 0 < I) (θ G t : ℝ) :
    gaussianPDF (location θ s I G) (var s I) t =
      ENNReal.ofReal (factor s I G)*tilt (quadratic θ s I G t) := by
  rw [tilt,← ENNReal.ofReal_mul (factor_pos hs hI G).le,quadratic_eq hs hI,
    gaussianPDF,gaussianPDFReal,factor,mul_assoc _ (exp _) (exp _),← exp_add,
    show -(G^2/(2*I))+(G^2/(2*I)-(t-location θ s I G)^2/(2*var s I)) =
      -(t-location θ s I G)^2/(2*var s I) by ring]

def scoreBand (θ s I G a κ : ℝ) (A : Set ℝ) (p : ℝ → ℝ≥0∞) (K : ℝ) :=
  ∀ t ∈ A,
    ENNReal.ofReal (1-κ)*tilt (quadratic θ s I G t - a*weight θ s t) ≤ ENNReal.ofReal K*p t ∧
    ENNReal.ofReal K*p t ≤ tilt (quadratic θ s I G t + a*weight θ s t)

theorem scoreBand.sandwich {p : ℝ → ℝ≥0∞} {K : ℝ} (h : scoreBand θ s I G a κ A p K)
    (hs : 0 < s) (hI : 0 < I) (hA : MeasurableSet A) :
    LocalAsymptoticNormality.sandwich (target θ s I G)
      (ENNReal.ofReal (factor s I G*K) • (volume.restrict A).withDensity p)
      A (weight θ s) a κ := by
  let q := gaussianPDF (location θ s I G) (var s I)
  have hq : Measurable q := measurable_gaussianPDF _ _
  have hp : target θ s I G = volume.withDensity q :=
    gaussianReal_of_var_ne_zero _ (var_pos hs hI).ne'
  let u := fun t => ENNReal.ofReal (exp (a*weight θ s t))
  let l := fun t => ENNReal.ofReal (exp (-(a*weight θ s t)))
  have hu : Measurable u := by unfold u weight;fun_prop
  have hl : Measurable l := by unfold l weight;fun_prop
  have he : ENNReal.ofReal (factor s I G*K) = ENNReal.ofReal (factor s I G)*ENNReal.ofReal K :=
    ENNReal.ofReal_mul (factor_pos hs hI _).le
  have hm : ENNReal.ofReal (factor s I G*K) • (volume.restrict A).withDensity p =
      (volume.restrict A).withDensity (ENNReal.ofReal (factor s I G*K) • p) :=
    (withDensity_smul' _ _ ENNReal.ofReal_ne_top).symm
  unfold LocalAsymptoticNormality.sandwich
  rw [hp,hm,← withDensity_mul _ hq (g := l) hl,← withDensity_mul _ hq (g := u) hu,
    restrict_withDensity hA,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with t ht
    have hh := mul_le_mul_right (h t ht).1 (ENNReal.ofReal (factor s I G))
    rw [sub_eq_add_neg (quadratic θ s I G t),tilt_add] at hh
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,he,q,l,gaussianPDF_location_eq hs hI]
    simp only [tilt] at hh ⊢
    convert hh using 1 <;> ac_rfl
  refine le_trans ?_ (Measure.restrict_le_self (μ := volume.withDensity (q*u)) (s := A))
  rw [restrict_withDensity hA]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hA] with t ht
  have hh := mul_le_mul_right (h t ht).2 (ENNReal.ofReal (factor s I G))
  rw [tilt_add] at hh
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,he,q,u,gaussianPDF_location_eq hs hI]
  simp only [tilt] at hh ⊢
  convert hh using 1 <;> ac_rfl

end NonparametricBayes.LocalAsymptoticNormality

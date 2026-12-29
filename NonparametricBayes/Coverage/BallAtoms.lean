/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BallEnergy
public import NonparametricBayes.Coverage.ExactQuantile

/-! # Exact Gaussian ball quantiles
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equation (3.1), p. 7. A single positive variance removes every atom. The remaining variances need only be summable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
variable {w : ℕ → ℝ≥0}

def radiusLaw (w : ℕ → ℝ≥0) := (standard ℕ).map (radial w)

theorem isProbabilityMeasure_radiusLaw (w : ℕ → ℝ≥0) : IsProbabilityMeasure (radiusLaw w) :=
  (Measure.isProbabilityMeasure_map_iff (radial_measurable w).aemeasurable).mpr
      (isProbabilityMeasure_standard _)
attribute [instance] isProbabilityMeasure_radiusLaw

theorem square_level_eq_zero (a : ℝ) :
    gaussianReal 0 1 {x | x^2 = a} = 0 := by
  apply gaussianReal_absolutelyContinuous 0 one_ne_zero
  refine measure_mono_null (t := ({√a,-√a} : Set ℝ)) ?_
    (((Set.finite_singleton _).insert _).measure_zero volume)
  intro x hx
  change x^2 = a at hx
  rw [← hx,sqrt_sq_eq_abs]
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  exact Or.inr (by rw [abs_of_nonpos h,neg_neg];rfl)

theorem measure_radiusLaw_singleton_eq_zero (h₀ : 0 < w 0) (hw : Summable fun i => (w i:ℝ)) (a : ℝ)
    :
    radiusLaw w {a} = 0 := by
  let G := gaussianReal 0 1
  let T := fun z : Seq × ℝ => Function.update z.1 0 z.2
  have ht : MeasurePreserving T ((standard ℕ).prod G) (standard ℕ) := measurePreserving_update_fst 0
  have hf := ht.quasiMeasurePreserving.ae (ae_energy_ne_top hw)
  have he : ∀ᵐ z ∂(standard ℕ).prod G, radial w (T z) ≠ a := by
    have hs : MeasurableSet {z | radial w (T z) ≠ a} :=
      ((radial_measurable w).comp ht.measurable (measurableSet_singleton a)).compl
    refine (Measure.ae_prod_iff_ae_ae hs).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hf] with z hz
    let b := energy (fun i => w (i+1)) (fun i => z (i+1))
    filter_upwards
      [hz,measure_eq_zero_iff_ae_notMem.mp (square_level_eq_zero ((a-b.toReal)/(w 0:ℝ)))]
      with x hx hn
    change energy w (Function.update z 0 x) ≠ ⊤ at hx
    intro h
    change (energy w (Function.update z 0 x)).toReal = a at h
    rw [energy_eq] at hx h
    have hb : b ≠ ⊤ := fun h' => hx (by change _ + b = _;rw [h',add_top])
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hb,
      ENNReal.toReal_ofReal (by positivity)] at h
    exact hn ((eq_div_iff (show 0 < (w 0:ℝ) from h₀).ne').mpr (by linarith))
  rw [radiusLaw,Measure.map_apply (radial_measurable _) (measurableSet_singleton _),
    ← ht.map_eq,Measure.map_apply ht.measurable
      ((radial_measurable _) (measurableSet_singleton _))]
  exact measure_eq_zero_iff_ae_notMem.mpr he

def cutoff (w : ℕ → ℝ≥0) (p : ℝ) := inverseCDF (radiusLaw w) p

theorem cutoff_eq (h₀ : 0 < w 0) (hw : Summable fun i => (w i:ℝ))
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    (standard ℕ) {z | radial w z ≤ cutoff w p} = ENNReal.ofReal p := by
  have hh := ofReal_cdf (radiusLaw w) (cutoff w p)
  rw [show cdf (radiusLaw w) (cutoff w p) = p from
    CredibleInterval.cdf_inverseCDF_eq hp (measure_radiusLaw_singleton_eq_zero h₀ hw _),radiusLaw,
    Measure.map_apply (radial_measurable w) measurableSet_Iic] at hh
  exact hh.symm

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.QuadraticDensity

/-! # Compare the pushforward of the retained fiber
GV (2017), Theorems 12.8–9, pp. 371–376. The map may be many-to-one. Restriction occurs before pushforward, and comparison occurs at image points.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : Measure X} {Λ : Measure Y} {T : X → Y} {A : Set Y} {B : Set X} {b : ℝ}

def Transport (M : Measure X) (B : Set X) (T : X → Y) (Λ : Measure Y) (A : Set Y) (b : ℝ) :=
  tilt (-b) • Λ.restrict A ≤ (M.restrict B).map T ∧ (M.restrict B).map T ≤ tilt b • Λ

theorem Transport.integrate (h : Transport M B T Λ A b)
    (ht : Measurable T) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    tilt (-b)*(∫⁻ y in A, g y ∂Λ) ≤ (∫⁻ x in B, g (T x) ∂M) ∧
    (∫⁻ x in B, g (T x) ∂M) ≤ tilt b * ∫⁻ y, g y ∂Λ := by
  rw [← lintegral_map hg ht]
  constructor
  · have he := lintegral_mono' h.1 (le_refl g)
    rwa [lintegral_smul_measure,smul_eq_mul] at he
  have he := lintegral_mono' h.2 (le_refl g)
  rwa [lintegral_smul_measure,smul_eq_mul] at he

theorem Transport.of_density {d : Y → ℝ≥0∞}
    (h : (M.restrict B).map T = (Λ.restrict A).withDensity d)
    (hb : ∀ᵐ y ∂Λ.restrict A, tilt (-b) ≤ d y ∧ d y ≤ tilt b) :
    Transport M B T Λ A b := by
  unfold Transport
  rw [h]
  have hk (s : ℝ) : tilt s • Λ.restrict A = (Λ.restrict A).withDensity (fun _ => tilt s) := by
    ext C hC
    rw [withDensity_apply _ hC,lintegral_const,Measure.restrict_apply_univ,
      smul_apply,smul_eq_mul]
  constructor
  · rw [hk]
    exact withDensity_mono (hb.mono fun _ h => h.1)
  have hu := withDensity_mono (show d ≤ᵐ[Λ.restrict A] (fun _ => tilt b) from
    hb.mono fun _ h => h.2)
  rw [← hk] at hu
  exact hu.trans (fun C => by
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self C) _)

/-- A full-law density can be used when other fibers have no incoming
mass on the image. No global injectivity is required. -/
theorem Transport.of_full {d : Y → ℝ≥0∞} (ht : Measurable T) (ha : MeasurableSet A)
    (h : M.map T = Λ.withDensity d) (hn : B =ᵐ[M] T ⁻¹' A)
    (hb : ∀ᵐ y ∂Λ.restrict A, tilt (-b) ≤ d y ∧ d y ≤ tilt b) :
    Transport M B T Λ A b := by
  refine Transport.of_density ?_ hb
  rw [Measure.restrict_congr_set hn,← Measure.restrict_map ht ha,h,restrict_withDensity ha]

end NonparametricBayes.LocalAsymptoticNormality

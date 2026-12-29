/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.HullPower
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Conditional mixture bound for two factors
GV (2017), Lemma D.6, p. 539. Absorb one density into the weights,
so the argument never divides by a marginal that can vanish.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]

theorem powerIntegral_binary_le {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {p : X → ℝ} {r : Y → ℝ} {q : J → X → ℝ} {s : J → Y → ℝ}
    {a b : ℝ} {U V : ℝ≥0∞} (hp : Measurable p) (hr : Measurable r)
    (hq : ∀ j, Measurable (q j)) (hs : ∀ j, Measurable (s j))
    (hp' : ∀ x, 0 ≤ p x) (hr' : ∀ y, 0 ≤ r y) (hq' : ∀ j x, 0 ≤ q j x)
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h1 : powerIntegral μ p (fun x => ∑ j, w j * q j x) a b ≤ U)
    (h2 : ∀ v : J → ℝ, (∀ j, 0 ≤ v j) →
      powerIntegral ν r (fun y => ∑ j, v j * s j y) a b ≤ ENNReal.ofReal ((∑ j, v j)^b) * V) :
    powerIntegral (μ.prod ν) (fun z => p z.1 * r z.2)
      (fun z => ∑ j, w j * (q j z.1 * s j z.2)) a b ≤ U * V := by
  let f := fun z : X × Y => ENNReal.ofReal ((p z.1 * r z.2)^a) *
    ENNReal.ofReal ((∑ j, w j * (q j z.1 * s j z.2))^b)
  let g := fun x => ENNReal.ofReal ((p x)^a) * ENNReal.ofReal ((∑ j, w j*q j x)^b)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (∫⁻ z, f z ∂μ.prod ν) ≤ U * V
  rw [lintegral_prod f hf.aemeasurable]
  refine le_trans ?_ (mul_le_mul_left h1 V)
  change _ ≤ (∫⁻ x, g x ∂μ) * V
  rw [← lintegral_mul_const V hg]
  apply lintegral_mono
  intro x
  let v := fun j => w j * q j x
  have hv (j : J) : 0 ≤ v j := mul_nonneg (hw j) (hq' j x)
  have he : (∫⁻ y, f (x,y) ∂ν) =
      ENNReal.ofReal ((p x)^a) * powerIntegral ν r (fun y => ∑ j, v j * s j y) a b := by
    rw [powerIntegral,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    simp only [f, v, Real.mul_rpow (hp' x) (hr' y),ENNReal.ofReal_mul (Real.rpow_nonneg (hp' x) a),
      mul_assoc]
  dsimp only
  rw [he]
  exact (mul_le_mul_of_nonneg_left (h2 v hv) zero_le).trans_eq (mul_assoc _ _ _).symm

end NonparametricBayes

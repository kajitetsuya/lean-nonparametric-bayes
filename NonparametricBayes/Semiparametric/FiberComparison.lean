/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FiberTransport

/-! # Obtain the integrated likelihood comparison on each retained slice
GV (2017), Equations (12.6)–(12.9), pp. 371–372, and (12.13)–(12.14), p. 375. Likelihood, prior transport, and loss of image mass have distinct costs.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : Measure X} {Λ : Measure Y} {T : X → Y} {A : Set Y} {B : Set X}
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} {q a b κ : ℝ}

/-- On `B`, the likelihood `f` equals `exp q * g ∘ T` up to a factor `exp (±a)`, for almost every
point. -/
def LAN (M : Measure X) (B : Set X) (T : X → Y) (f : X → ℝ≥0∞)
    (g : Y → ℝ≥0∞) (q a : ℝ) :=
  ∀ᵐ x ∂M.restrict B, tilt (q-a)*g (T x) ≤ f x ∧ f x ≤ tilt (q+a)*g (T x)

omit [MeasurableSpace Y] in
theorem LAN.of_remainder {r : X → ℝ}
    (h : ∀ᵐ x ∂M.restrict B, f x = tilt (q+r x)*g (T x) ∧ |r x| ≤ a) :
    LAN M B T f g q a := by
  filter_upwards [h] with x hx
  rw [hx.1]
  exact ⟨mul_le_mul_left (tilt_mono (by linarith [(abs_le.mp hx.2).1])) _,
    mul_le_mul_left (tilt_mono (by linarith [(abs_le.mp hx.2).2])) _⟩

omit [MeasurableSpace Y] in
theorem LAN.integrated (h : LAN M B T f g q a) :
    tilt (q-a)*(∫⁻ x in B, g (T x) ∂M) ≤ (∫⁻ x in B, f x ∂M) ∧
    (∫⁻ x in B, f x ∂M) ≤ tilt (q+a)*(∫⁻ x in B, g (T x) ∂M) := by
  have h₁ := lintegral_mono_ae (h.mono fun _ hx => hx.1)
  have h₂ := lintegral_mono_ae (h.mono fun _ hx => hx.2)
  rw [lintegral_const_mul' _ _ (by unfold tilt;finiteness)] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem fiber_estimate (ht : Measurable T) (hg : Measurable g)
    (hl : LAN M B T f g q a) (hp : Transport M B T Λ A b)
    (hi : ENNReal.ofReal (1-κ)*(∫⁻ y, g y ∂Λ) ≤ ∫⁻ y in A, g y ∂Λ) :
    ENNReal.ofReal (1-κ)*tilt (q-(a+b))*(∫⁻ y, g y ∂Λ) ≤ (∫⁻ x in B, f x ∂M) ∧
    (∫⁻ x in B, f x ∂M) ≤ tilt (q+(a+b))*(∫⁻ y, g y ∂Λ) := by
  obtain ⟨h₁,h₂⟩ := hp.integrate ht hg
  obtain ⟨h₃,h₄⟩ := hl.integrated
  constructor
  · refine le_trans ?_ ((mul_le_mul_right ((mul_le_mul_right hi _).trans h₁) _).trans h₃)
    rw [show q-(a+b) = (q-a)+ -b by ring,tilt_add]
    exact le_of_eq (by ac_rfl)
  refine (h₄.trans (mul_le_mul_right h₂ _)).trans_eq ?_
  rw [← add_assoc,tilt_add (q+a),mul_assoc]

end NonparametricBayes.LocalAsymptoticNormality

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LogDensityUpper
public import NonparametricBayes.Contraction.HellingerTriangle

/-! # Bounded exponential families over arbitrary base laws
GV (2017), Lemmas 9.2–9.4, pp. 235–236. The L² comparison
for the reverse direction uses the difference modulo constants.
The normalizer is absorbed by this quotient.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q μ : Measure X}
    {f g : X → ℝ} {M : ℝ}

/-- The integral of `f ^ 2`, as an extended nonnegative number. -/
def squareEnergy (μ : Measure X) (f : X → ℝ) :=
  ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ

/-- The law `P` has density `exp (f - c)` relative to `μ`, with `|f| ≤ M` almost everywhere and
`|c| ≤ M`. -/
def BoundedTilt (μ P : Measure X) (f : X → ℝ) (M : ℝ) : Prop :=
  Measurable f ∧ (∀ᵐ x ∂μ, |f x| ≤ M) ∧
    ∃ c : ℝ, |c| ≤ M ∧ P = μ.withDensity (fun x => ENNReal.ofReal (exp (f x-c)))

theorem BoundedTilt.absolutelyContinuous (h : BoundedTilt μ P f M) : P ≪ μ := by
  obtain ⟨_,_,_,_,he⟩ := h
  rw [he]
  exact withDensity_absolutelyContinuous _ _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem BoundedTilt.finiteKL_and_kl_le (hp : BoundedTilt μ P f M) (hq : BoundedTilt μ Q g M) :
    FiniteKL P Q ∧ kl P Q ≤ ENNReal.ofReal (exp (4*M)) * squareEnergy μ (fun x => f x-g x) := by
  obtain ⟨hf,hf',a,ha,he⟩ := hp
  obtain ⟨hg,hg',b,_,hv⟩ := hq
  have hu : ∀ᵐ x ∂μ, f x-a ≤ 2*M := hf'.mono fun x hx => by linarith [abs_le.mp hx,abs_le.mp ha]
  have ht : ∀ᵐ x ∂μ, |(f x-a)-(g x-b)-(b-a)| ≤ 2*M := by
    filter_upwards [hf',hg'] with x hx hy
    rw [show f x-a-(g x-b)-(b-a) = f x-g x by ring,two_mul]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  have h := finiteKL_and_kl_le_ofReal_exp (f := fun x => f x-a) (g := fun x => g x-b)
    (by fun_prop) (by fun_prop) he hv hu ht
  simp_rw [show 2*M+2*M = 4*M by ring,show ∀ x, f x-a-(g x-b)-(b-a) = f x-g x by intro x;ring] at h
  exact h

theorem BoundedTilt.energy_le (hp : BoundedTilt μ P f M) (hq : BoundedTilt μ Q g M) :
    ∃ d : ℝ, squareEnergy μ (fun x => f x-g x-d) ≤
      ENNReal.ofReal (4*exp (2*M)) * hellingerSq P Q := by
  obtain ⟨hf,hf',a,ha,he⟩ := hp
  obtain ⟨hg,hg',b,hb,hv⟩ := hq
  have hu : ∀ᵐ x ∂μ, -(2*M) ≤ f x-a ∧ -(2*M) ≤ g x-b := by
    filter_upwards [hf',hg'] with x hx hy
    constructor <;> linarith [abs_le.mp hx,abs_le.mp hy,abs_le.mp ha,abs_le.mp hb]
  refine ⟨a-b,?_⟩
  have h := le_log_density (f := fun x => f x-a) (g := fun x => g x-b)
    (by fun_prop) (by fun_prop) he hv hu
  simp_rw [show ∀ x, f x-a-(g x-b) = f x-g x-(a-b) by intro x;ring] at h
  exact h

theorem squareEnergy_triangle (μ : Measure X) {f g h : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    squareEnergy μ (fun x => f x-h x) ≤ 2 *
      (squareEnergy μ (fun x => f x-g x) + squareEnergy μ (fun x => g x-h x)) := by
  unfold squareEnergy
  rw [← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal ((f x-g x)^2)) by fun_prop),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  refine lintegral_mono fun x => ?_
  have hs : (f x-h x)^2 ≤ 2*((f x-g x)^2+(g x-h x)^2) := by
    nlinarith [sq_nonneg (f x+h x-2*g x)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal hs

end NonparametricBayes

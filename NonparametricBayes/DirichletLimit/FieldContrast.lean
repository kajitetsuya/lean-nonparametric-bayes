/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.KieferLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! # A contrast description of centered Gaussian fields
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The index set can be arbitrary, including repeated points in finite tests.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {S T : Type}

def wave (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

def spectrum (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)/2)

def Centered (P : Measure Ω) (X : Ω → T → ℝ) (C : T → T → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (x : J → T) (w : J → ℝ),
    (∫ ω, wave (∑ i, w i*X ω (x i)) ∂P) =
      spectrum (∑ i, ∑ j, w i*w j*C (x i) (x j))

variable {X : Ω → T → ℝ} {C D : T → T → ℝ} {Y : Ω' → T → ℝ}

theorem Centered.reindex (h : Centered P X C) (f : S → T) :
    Centered P (fun ω s => X ω (f s)) (fun i j => C (f i) (f j)) :=
  fun J _ x w => h J (f ∘ x) w

theorem Centered.scale (h : Centered P X C) (a : T → ℝ) :
    Centered P (fun ω i => a i*X ω i) (fun i j => a i*a j*C i j) := by
  intro J hJ x w
  have he := h J x (fun i => w i*a (x i))
  simp only [mul_assoc] at he ⊢
  refine he.trans ?_
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem spectrum_add (a b : ℝ) : spectrum (a+b) = spectrum a * spectrum b := by
  rw [spectrum,spectrum,spectrum,Complex.ofReal_add,neg_add,add_div,Complex.exp_add]

theorem Centered.add [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : Centered P X C) (g : Centered Q Y D) :
    Centered (P.prod Q) (fun z i => X z.1 i + Y z.2 i) (fun i j => C i j + D i j) := by
  intro J hJ x w
  simp only [mul_add,Finset.sum_add_distrib,wave_add,spectrum_add]
  rw [integral_prod_mul (f := fun ω => wave (∑ i, w i*X ω (x i)))
    (g := fun ω => wave (∑ i, w i*Y ω (x i))),h J x w,g J x w]

theorem Centered.pull {Z : Ω' → Ω} (h : Centered P X C)
    (hm : ∀ i, Measurable (fun ω => X ω i)) (hz : MeasurePreserving Z Q P) :
    Centered Q (fun ω => X (Z ω)) C := by
  intro J hJ x w
  rw [← h J x w,← hz.map_eq,integral_map hz.measurable.aemeasurable]
  apply Measurable.aestronglyMeasurable
  unfold wave
  fun_prop

theorem Centered.congr (h : Centered P X C) {X' : Ω → T → ℝ} {C' : T → T → ℝ}
    (hx : ∀ ω i, X ω i = X' ω i) (hc : ∀ i j, C i j = C' i j) :
    Centered P X' C' := by
  rwa [← funext (fun ω => funext (hx ω)),← funext (fun i => funext (hc i))]

end NonparametricBayes.KieferCoupling

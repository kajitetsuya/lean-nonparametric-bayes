/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.FieldLaw

/-! # Linear interpolation and recentering of Gaussian fields
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Finite linear combinations at each index permit different times, including collisions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S T : Type}
    {X : Ω → T → ℝ} {C : T → T → ℝ}

theorem Centered.linear (h : Centered P X C) {I : Type} [Fintype I]
    (k : S → I → T) (a : S → I → ℝ) :
    Centered P (fun ω s => ∑ i, a s i * X ω (k s i))
      (fun s t => ∑ i, ∑ j, a s i*a t j*C (k s i) (k t j)) := by
  intro J hJ x w
  have he := h (J × I) (fun u => k (x u.1) u.2) (fun u => w u.1*a (x u.1) u.2)
  simp only [Fintype.sum_prod_type] at he
  simp_rw [Finset.mul_sum,← mul_assoc]
  simp only [← mul_assoc] at he
  refine he.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Centered.subtract (h : Centered P X C) (k : S → T) (t : T) (a : S → ℝ) :
    Centered P (fun ω s => X ω (k s) - a s * X ω t)
      (fun i j => C (k i) (k j) - a i*C t (k j) - a j*C (k i) t + a i*a j*C t t) := by
  refine (h.linear (fun s (b : Bool) => if b then k s else t)
    (fun s b => if b then 1 else -a s)).congr ?_ ?_
  · intro ω s
    simp
    ring
  intro i j
  simp
  ring

end NonparametricBayes.KieferCoupling

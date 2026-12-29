/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletMixture

/-! # Concatenating and splitting unit Dirichlet vectors
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Allow unequal positive lengths and work on the full vector law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {I J : Type*} [Fintype I] [DecidableEq J]
    {A : Type*} [AddCommMonoid A] {n m : ℕ}

theorem groupMass_eq {f : I → J} (hf : Function.Injective f) (x : I → A) (i : I) :
    groupMass f x (f i) = x i := by
  let _ : Unique {j // f j = f i} := ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext (hf j.property)⟩
  unfold groupMass
  rw [Fintype.sum_unique]
  rfl

theorem groupMass_eq_zero {f : I → J} (x : I → A) {j : J} (h : ∀ i, f i ≠ j) :
    groupMass f x j = 0 := by
  have : IsEmpty {i // f i = j} := ⟨fun i => h i.val i.property⟩
  simp [groupMass]

def leftPad (m : ℕ) (x : Fin n → A) := groupMass (Fin.castAdd m) x
def rightPad (n : ℕ) (x : Fin m → A) := groupMass (Fin.natAdd n) x

theorem leftPad_eq (m : ℕ) (x : Fin n → A) (i : Fin n) :
    leftPad m x (Fin.castAdd m i) = x i :=
  groupMass_eq (f := Fin.castAdd m) (by
    intro i j h
    have he := congrArg Fin.val h
    exact Fin.ext he) x i

theorem rightPad_eq (n : ℕ) (x : Fin m → A) (i : Fin m) :
    rightPad n x (Fin.natAdd n i) = x i := by
  apply groupMass_eq _ x i
  intro i j h
  have he := congrArg Fin.val h
  simp at he
  exact Fin.ext he

theorem leftPad_eq_zero (x : Fin n → A) (i : Fin m) :
    leftPad m x (Fin.natAdd n i) = 0 := by
  apply groupMass_eq_zero
  intro j h
  have he := congrArg Fin.val h
  simp at he
  omega

theorem rightPad_eq_zero (x : Fin m → A) (i : Fin n) :
    rightPad n x (Fin.castAdd m i) = 0 := by
  apply groupMass_eq_zero
  intro j h
  have he := congrArg Fin.val h
  simp at he
  omega

def joinMass (z : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ) :=
  convexVector ((leftPad m z.1.1,rightPad n z.1.2),z.2)

theorem joinMass_measurable :
    Measurable (joinMass (n := n) (m := m)) :=
  measurable_convexVector.comp (((measurable_groupMass _).prodMap
    (measurable_groupMass _)).prodMap measurable_id)

theorem join_left_eq (x : Fin n → ℝ) (y : Fin m → ℝ) (v : ℝ) (i : Fin n) :
    joinMass ((x,y),v) (Fin.castAdd m i) = v*x i := by
  simp [joinMass,convexVector,leftPad_eq,rightPad_eq_zero]

theorem join_right_eq (x : Fin n → ℝ) (y : Fin m → ℝ) (v : ℝ) (i : Fin m) :
    joinMass ((x,y),v) (Fin.natAdd n i) = (1-v)*y i := by
  simp [joinMass,convexVector,leftPad_eq_zero,rightPad_eq]

end NonparametricBayes.KieferCoupling

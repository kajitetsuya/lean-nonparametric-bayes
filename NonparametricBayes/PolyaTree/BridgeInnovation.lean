/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BridgeFlow
public import NonparametricBayes.PolyaTree.NormalContrasts

/-! # Bridge innovations and conditional second moments
Castillo (2017), Theorem 3, pp. 2080–2081. Empty cells are
allowed in the Gaussian law. Innovations at them vanish.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Real
namespace NonparametricBayes

variable (P : Measure (ℕ → Bool))

def innovationWeights (l : List Bool) (d : ℝ) (i : Bool) :=
  if i then -d * binaryTransition P l * √(binaryMass P (true::l))
  else d * (1-binaryTransition P l) * √(binaryMass P (false::l))

def mergeTest (w : List Bool → ℝ) (l : List Bool) :=
  binaryTransition P l*w (false::l) + (1-binaryTransition P l)*w (true::l)

theorem bridgeMass_add (z : List Bool → Bool → ℝ) (l : List Bool) :
    bridgeMass P z (false::l) + bridgeMass P z (true::l) = bridgeMass P z l := by
  rw [bridgeMass,bridgeMass]
  ring

variable [IsProbabilityMeasure P]

theorem pairContrast_eq_binaryMass (l : List Bool) (d : ℝ) (z : List Bool → Bool → ℝ) :
    pairContrast (innovationWeights P l d) (z l) = d * (binaryMass P l*gaussianSplit P z l) := by
  obtain ⟨_,_,h0,h1⟩ := (binaryFlow_binaryMass P).2 l
  have he : binaryMass P (false::l) + binaryMass P (true::l) = binaryMass P l := by
    rw [h0,h1]
    ring
  simp only [pairContrast,Fintype.sum_bool,innovationWeights,ite_true,Bool.false_eq_true,ite_false,
    gaussianSplit,splitLimit,he]
  by_cases hp : binaryMass P l = 0
  · rw [h0,h1,hp]
    simp
  have ht : 1-binaryTransition P l = binaryMass P (true::l) / binaryMass P l := by
    rw [h1,mul_div_cancel_left₀ _ hp]
  rw [ht,binaryTransition]
  field_simp
  ring

theorem bridgeMass_add_bridgeMass_eq_mergeTest (w : List Bool → ℝ) (l : List Bool)
    (z : List Bool → Bool → ℝ) :
    w (false::l)*bridgeMass P z (false::l) + w (true::l)*bridgeMass P z (true::l) =
      mergeTest P w l * bridgeMass P z l +
        pairContrast (innovationWeights P l (w (false::l)-w (true::l))) (z l) := by
  rw [pairContrast_eq_binaryMass,bridgeMass,bridgeMass,mergeTest]
  ring

theorem merge_first_eq (w : List Bool → ℝ) (l : List Bool) :
    binaryMass P (false::l)*w (false::l) + binaryMass P (true::l)*w (true::l) =
      binaryMass P l * mergeTest P w l := by
  obtain ⟨_,_,h0,h1⟩ := (binaryFlow_binaryMass P).2 l
  rw [h0,h1,mergeTest]
  ring

theorem merge_second_eq (w : List Bool → ℝ) (l : List Bool) :
    binaryMass P (false::l)*w (false::l)^2 + binaryMass P (true::l)*w (true::l)^2 =
      binaryMass P l * (mergeTest P w l)^2 +
      ∑ b, (innovationWeights P l (w (false::l)-w (true::l)) b)^2 := by
  obtain ⟨_,_,h0,h1⟩ := (binaryFlow_binaryMass P).2 l
  simp only [Fintype.sum_bool,innovationWeights,ite_true,Bool.false_eq_true,ite_false,
    mul_pow,Real.sq_sqrt ((binaryFlow_binaryMass P).2 (false::l)).1,
    Real.sq_sqrt ((binaryFlow_binaryMass P).2 (true::l)).1]
  rw [h0,h1,mergeTest]
  ring

end NonparametricBayes

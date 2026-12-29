/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.MeanDecay

/-! # Simultaneous bootstrap and posterior coordinates
GV (2017), Theorem 12.2. Work on one realization using independent
unit exponentials and a prior draw. A common event suffices
for every measurable coordinate, even for an uncountable class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X I : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q] {n : ℕ}

def exponentials (n : ℕ) := Measure.pi (fun _ : Fin n => expMeasure 1)
theorem isProbabilityMeasure_exponentials (n : ℕ) : IsProbabilityMeasure (exponentials n) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold exponentials;infer_instance

attribute [local instance] isProbabilityMeasure_exponentials

def weighted (x : Fin n → X) (i : Fin n) :=
  atomicDraw x (fun _ => 1) (x i) ∘ proportions

theorem measurePreserving_weighted (x : Fin n → X) (i : Fin n) :
    MeasurePreserving (weighted x i) (exponentials n) (bayesianBootstrap x i) :=
  ⟨(measurable_atomicDraw _ _ _).comp measurable_proportions,rfl⟩

theorem ae_simultaneous_pos (x : Fin n → X) (i : Fin n) :
    ∀ᵐ y ∂exponentials n, 0 < ∑ j, y j ∧
      ∀ f : X → ℝ, Measurable f → atMeasure f (weighted x i y) =
        ∑ j, (y j / ∑ k, y k)*f (x j) := by
  filter_upwards [ae_sum_pos_and_onFace_one i] with y hy
  refine ⟨hy.1,fun f hf => ?_⟩
  unfold atMeasure weighted
  rw [Function.comp_apply,atomicDraw_coe x _ _ hy.2,integral_atomicMass x
    (fun j => (hy.2.2 j).1) hf.stronglyMeasurable]
  rfl

def posteriorSpace (D : Measure (ProbabilityMeasure X)) (a : ℝ) (n : ℕ) :=
  augment D (exponentials n) a n

theorem measurePreserving_realizes (h : IsDirichletProcess α D) {x : Fin n → X} (i : Fin n)
    (hq : IsDirichletProcess (α+∑ j, Measure.dirac (x j)) Q) :
    MeasurePreserving (lifted (weighted x i)) (posteriorSpace D (α.real univ) n) Q :=
  measurePreserving_lifted_posterior h (measurePreserving_weighted x i) hq

def bootstrap (x : Fin n → X) (i : Fin n) (f : I → X → ℝ) (y : Fin n → ℝ) :=
  fluctuation n f (fun j => empirical (f j) x) (weighted x i y)

def posterior (x : Fin n → X) (i : Fin n) (f : I → X → ℝ) (Q : Measure (ProbabilityMeasure X))
    (a : Bool) (z : Input X (Fin n → ℝ)) :=
  fluctuation n f (shifted Q x f a) (lifted (weighted x i) z)

end NonparametricBayes.BridgeLimit

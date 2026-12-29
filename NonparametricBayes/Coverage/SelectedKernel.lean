/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.EvidenceChoice
public import NonparametricBayes.Coverage.SieveDiameter

/-! # The empirical posterior as a kernel
Rousseau and Szabó, arXiv:1609.05067v4, Equations (16)–(18), PDF pp. 13–14. The label and the conditional update use the same observation. No independence is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem diagonal_measurable {Z : Type*} [MeasurableSpace Z] {f : Y → ℕ}
    (hf : Measurable f) {g : ℕ → Y → Z} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun y => g (f y) y) := by
  intro A hA
  have h : (fun y => g (f y) y) ⁻¹' A = ⋃ i : ℕ, (f ⁻¹' {i}) ∩ (g i ⁻¹' A) := by
    ext y
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton _)).inter (hg i hA)

def selected (K : ℕ → Kernel Y X) {f : Y → ℕ} (hf : Measurable f) : Kernel Y X where
  toFun y := K (f y) y
  measurable' := diagonal_measurable hf (fun i => (K i).measurable)

theorem isMarkovKernel_selected (K : ℕ → Kernel Y X) [∀ i, IsMarkovKernel (K i)]
    {f : Y → ℕ} (hf : Measurable f) : IsMarkovKernel (selected K hf) where
  isProbabilityMeasure y := show IsProbabilityMeasure (K (f y) y) by infer_instance
attribute [instance] isMarkovKernel_selected

variable {ρ : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ρ i)]
    {w : ℕ → Y → X → ℝ≥0∞}

def empirical (ρ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (ρ i)]
    (hw : ∀ i, Measurable (Function.uncurry (w i))) {f : Y → ℕ} (hf : Measurable f) :=
  selected (fun i => updateKernel (ρ i) (w i) (hw i) (Kernel.const Y (ρ i))) hf

theorem isMarkovKernel_empirical (hw : ∀ i, Measurable (Function.uncurry (w i)))
    {f : Y → ℕ} (hf : Measurable f) : IsMarkovKernel (empirical ρ hw hf) := by
  unfold empirical
  infer_instance
attribute [instance] isMarkovKernel_empirical

theorem empirical_apply (hw : ∀ i, Measurable (Function.uncurry (w i)))
    {f : Y → ℕ} (hf : Measurable f) (y : Y) :
    empirical ρ hw hf y = weightedUpdate (ρ (f y)) (w (f y) y) (ρ (f y)) := rfl

theorem empirical_leakage_le {P : Measure Y} [IsProbabilityMeasure P]
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    {f : Y → ℕ} (hf : Measurable f) {S : Finset ℕ}
    (hmax : ∀ᵐ y ∂P, best ρ w S y (f y))
    {j : ℕ} (hj : j ∈ S) {b p : ℝ≥0∞} (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : p ∈ Ioo (0:ℝ≥0∞) ∞) {A : ℕ → Set X}
    (he : ∀ i ∈ S, ∀ x ∈ A i, (∫⁻ y, w i y x ∂P) ≤ 1)
    (ha : ∀ i ∈ S, MeasurableSet (A i))
    (hfin : ∀ᵐ y ∂P, ∀ i ∈ S, evidence (ρ i) (w i) y < ∞) :
    P {y | p ≤ empirical ρ hw hf y (A (f y))} ≤
      P {y | evidence (ρ j) (w j) y < b} + (∑ i ∈ S, ρ i (A i))/(p*b) := by
  refine (measure_mono_ae ?_).trans (selected_leakage_le hj hb hp (fun i _ => hw i) he ha hfin)
  filter_upwards [hmax] with y hy h
  exact ⟨f y,hy,h⟩

end NonparametricBayes.SieveCoverage

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SectionError
public import NonparametricBayes.PolyaTree.WeightedTruncation

/-! # Uniform conditional bounded Lipschitz comparisons
Castillo (2017), Theorem 3, pp. 2080–2081. Tests need only
satisfy the comparison almost surely along the coupling. The
exceptional set may depend on the test and the sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X U I : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {P : Measure X} {ν : Measure U} [IsProbabilityMeasure ν]

def CoupledTests (ν : Measure U) (w : I → ℝ) (Y Z : U → I → ℝ) (f g : U → ℝ) :=
  Integrable f ν ∧ Integrable g ν ∧ (∀ᵐ u ∂ν, |f u-g u| ≤ 2) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᵐ u ∂ν, (∀ i, |Y u i-Z u i| ≤ ε*w i) → |f u-g u| ≤ ε

def testFailure (ν : Measure U) (w : I → ℝ) (δ : ℝ) (Y Z : X × U → I → ℝ) :=
  {x : X | ∃ f g, CoupledTests ν w (fun u => Y (x,u)) (fun u => Z (x,u)) f g ∧
    δ < |(∫ u, f u ∂ν) - ∫ u, g u ∂ν|}

theorem measure_testFailure_le (P : Measure X) (ν : Measure U) [IsProbabilityMeasure ν]
    (w : I → ℝ) {δ : ℝ} (hδ : 0 < δ) (Y Z : X × U → I → ℝ) :
    P (testFailure ν w δ Y Z) ≤
      (P.prod ν) (weightGap w (δ/2) Y Z) / ENNReal.ofReal (δ/4) := by
  refine (measure_mono ?_).trans (outer_section_error_le _ (by positivity : 0 < δ/4))
  rintro x ⟨f,g,⟨hf,hg,hb,hl⟩,he⟩
  refine integral_error_le_of_gap hf hg hb hδ ?_ he
  filter_upwards [hl (δ/2) (half_pos hδ)] with u hu hx
  exact hu fun i => le_of_not_gt fun hi => hx ⟨i,hi⟩

theorem testFailure_tendsto {D : ℕ → Type*} [∀ n, MeasurableSpace (D n)]
    (P : ∀ n, Measure (D n)) (ν : Measure U) [IsProbabilityMeasure ν]
    (w : I → ℝ) (Y Z : ∀ n, D n × U → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => ((P n).prod ν) (weightGap w ε (Y n) (Z n))) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => P n (testFailure ν w δ (Y n) (Z n))) atTop (𝓝 0) := by
  have hp := (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ/4)).ne'
  have ht := ENNReal.Tendsto.mul (h (δ/2) (half_pos hδ)) (Or.inr (ENNReal.inv_ne_top.mpr hp))
    (tendsto_const_nhds (x := (ENNReal.ofReal (δ/4))⁻¹)) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  simpa only [div_eq_mul_inv] using measure_testFailure_le (P n) ν w hδ (Y n) (Z n)

end NonparametricBayes

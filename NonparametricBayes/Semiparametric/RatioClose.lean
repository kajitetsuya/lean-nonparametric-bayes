/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BoundedMeans
public import NonparametricBayes.Semiparametric.ShiftMass

/-! # Mass ratios with nearly equal numerators
Ray and van der Vaart, Annals of Statistics 48 (2020), proofs of Theorems 1 and 2, pp. 14–17 of the PDF. If the logarithms of two integrands are uniformly close, the limits of their mass ratios agree. The parameter spaces can change along the filter.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.CausalInference

open FractionalPosterior

variable {I : Type*} {l : Filter I}

/-- Two sequences that agree up to factors close to one have the same limit. The theorem treats the limit one. -/
theorem tendsto_close {r r' : I → ℝ≥0∞} (h : Tendsto r' l (𝓝 1))
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, r i ≤ ENNReal.ofReal (exp ε)*r' i ∧ r' i ≤ ENNReal.ofReal (exp ε)*r i) : Tendsto r l (𝓝 1) := by
  have h₂ (s : ℝ) : Tendsto (fun ε : ℝ => ENNReal.ofReal (exp (s*ε))) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun ε : ℝ => ENNReal.ofReal (exp (s*ε)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h₃ := h.tendsto 0
    simp only [mul_zero,exp_zero,ENNReal.ofReal_one] at h₃
    exact h₃.mono_left nhdsWithin_le_nhds
  have h₃ (ε : ℝ) : ENNReal.ofReal (exp (-ε))*ENNReal.ofReal (exp ε) = 1 := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_add_cancel,exp_zero,ENNReal.ofReal_one]
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨ε,h₄,hε⟩ := (((h₂ (-1)).eventually_const_lt ha).and self_mem_nhdsWithin).exists
    rw [neg_one_mul] at h₄
    have h₅ : Tendsto (fun i => ENNReal.ofReal (exp (-ε))*r' i) l (𝓝 (ENNReal.ofReal (exp (-ε)))) := by
      simpa only [mul_one] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [h₅.eventually_const_lt h₄,h₁ ε hε] with i h₆ h₇
    refine h₆.trans_le ((mul_le_mul_right h₇.2 _).trans_eq ?_)
    rw [← mul_assoc,h₃,one_mul]
  · obtain ⟨ε,h₄,hε⟩ := (((h₂ 1).eventually_lt_const ha).and self_mem_nhdsWithin).exists
    rw [one_mul] at h₄
    have h₅ : Tendsto (fun i => ENNReal.ofReal (exp ε)*r' i) l (𝓝 (ENNReal.ofReal (exp ε))) := by
      simpa only [mul_one] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [h₅.eventually_lt_const h₄,h₁ ε hε] with i h₆ h₇
    exact h₇.1.trans_lt h₆

/-- The integral over a set is monotone up to a factor. -/
theorem setLIntegral_factor_le {X : Type*} [MeasurableSpace X] {ρ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {g g' : X → ℝ≥0∞} {ε : ℝ}
    (h : ∀ x ∈ S, g x ≤ ENNReal.ofReal (exp ε)*g' x) : ∫⁻ x in S, g x ∂ρ ≤ ENNReal.ofReal (exp ε)*∫⁻ x in S, g' x ∂ρ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hS h

variable {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)] {ρ : ∀ i, Measure (Θ i)} {H : ∀ i, Set (Θ i)} {g g' w : ∀ i, Θ i → ℝ≥0∞}

/-- A mass ratio still tends to one if the logarithm of the numerator changes by a uniformly small amount. -/
theorem tendsto_ratioMass (hH : ∀ i, MeasurableSet (H i))
    (h : Tendsto (fun i => ratioMass (ρ i) (H i) (g' i) (w i)) l (𝓝 1))
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ ∈ H i, g i θ ≤ ENNReal.ofReal (exp ε)*g' i θ ∧ g' i θ ≤ ENNReal.ofReal (exp ε)*g i θ) :
    Tendsto (fun i => ratioMass (ρ i) (H i) (g i) (w i)) l (𝓝 1) := by
  refine tendsto_close h fun ε hε => ?_
  filter_upwards [h₁ ε hε] with i hi
  simp only [ratioMass,← mul_div_assoc]
  exact ⟨ENNReal.div_le_div_right (setLIntegral_factor_le (hH i) fun θ hθ => (hi θ hθ).1) _,
    ENNReal.div_le_div_right (setLIntegral_factor_le (hH i) fun θ hθ => (hi θ hθ).2) _⟩

end NonparametricBayes.CausalInference

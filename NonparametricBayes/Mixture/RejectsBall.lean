/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.QuadraticPrior

/-! # A rejected neighborhood rules out faster contraction
GV (2017), Definitions 8.1 and 8.34, pp. 192–193 and 218,
and Theorem 9.9, p. 241. Rejecting the entire small ball
contradicts contraction at every little-o rate.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem Rejects.not_contracts {X Θ : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {d : ∀ i, Θ i → ℝ} {r ε : ℕ → ℝ}
    (h : Rejects atTop P R (fun i => {θ | d i θ ≤ r i}))
    (hr : ∀ᶠ i in atTop, 0 < r i) (he : ∀ᶠ i in atTop, 0 < ε i)
    (ht : Tendsto (fun i => ε i/r i) atTop (𝓝 0)) :
    ¬ Contracts atTop P R (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (ε i)) := by
  intro hu
  have hm : Tendsto (fun i => ε i/r i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,(he.and hr).mono fun _ hi => div_pos hi.1 hi.2⟩
  have hM := tendsto_inv_nhdsGT_zero.comp hm
  have hall : Rejects atTop P R (fun _ => univ) := by
    refine (h.union (hu _ hM)).mono ?_
    filter_upwards [hr,he] with i hi he'
    intro θ _
    rcases le_total (d i θ) (r i) with hh | hh
    · exact Or.inl hh
    right
    change ENNReal.ofReal ((ε i/r i)⁻¹) * ENNReal.ofReal (ε i) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity),inv_div,div_mul_cancel₀ _ he'.ne']
    exact ENNReal.ofReal_le_ofReal hh
  have hh := hall 1 zero_lt_one ENNReal.one_lt_top
  simp at hh

end NonparametricBayes

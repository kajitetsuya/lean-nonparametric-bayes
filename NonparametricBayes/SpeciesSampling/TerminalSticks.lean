/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.IndependentStick
public import NonparametricBayes.Dirichlet.ProcessBeta

/-! # Finite termination of beta stick allocations
GV (2017), Theorem 14.33(ii), pp. 465–466. The last fraction is one,
not a beta law with second shape zero. All later weights vanish.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace NonparametricBayes

/-- Stop after m ordinary breaks by giving the whole remainder to cell m. -/
def stopBreak (m : ℕ) (v : ℕ → ℝ) (j : ℕ) : ℝ := if j < m then v j else 1

theorem terminal_allocation (m : ℕ) {v : ℕ → ℝ} (hv : ∀ i < m, v i ∈ Ioo 0 1) :
    HasSum (stickWeight (stopBreak m v)) 1 ∧
    (∀ i ≤ m, 0 < stickWeight (stopBreak m v) i) ∧
    (∀ i > m, stickWeight (stopBreak m v) i = 0) ∧
    stickWeight (stopBreak m v) m = 1 - ∑ i ∈ Finset.range m, stickWeight v i := by
  have hz (i) (hi : m < i) : stickRemainder (stopBreak m v) i = 0 := by
    unfold stickRemainder
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [stopBreak])
  have ht (i) (hi : m < i) : stickWeight (stopBreak m v) i = 0 := by
    rw [stickWeight, hz i hi, zero_mul]
  have he (i) (hi : i ≤ m) : stickRemainder (stopBreak m v) i = stickRemainder v i := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [stopBreak, ite_eq_left ((Finset.mem_range.mp hj).trans_le hi)]
  refine ⟨?_,?_,ht,?_⟩
  · have hs := stick_sum (stopBreak m v) (m+1)
    rw [hz _ (Nat.lt_succ_self m), sub_zero] at hs
    rw [← hs]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ht i (by simp at hi; omega)
  · intro i hi
    rw [stickWeight, he i hi]
    refine mul_pos (Finset.prod_pos ?_) ?_
    · intro j hj
      exact sub_pos.mpr (hv j ((Finset.mem_range.mp hj).trans_le hi)).2
    · unfold stopBreak
      split
      · exact (hv i ‹i < m›).1
      exact zero_lt_one
  · rw [stickWeight, he m le_rfl, stick_sum]
    simp [stopBreak]

theorem ae_beta_open_interval_mem_Ioo (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Ioo 0 1 := by
  rw [ae_iff]
  change betaMeasure a b (Ioo 0 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  apply setLIntegral_eq_zero measurableSet_Ioo.compl
  intro x hx
  by_cases h : 0 < x
  · exact betaPDF_eq_zero_of_one_le (le_of_not_gt fun h' => hx ⟨h,h'⟩)
  exact betaPDF_eq_zero_of_nonpos (le_of_not_gt h)

/-- For concentration −(m+1)σ with σ negative the second shape is
positive exactly before the terminal stick. -/
theorem finite_pitmanYor_shapes {σ : ℝ} (hs : σ < 0) (m i : ℕ) :
    0 < 1-σ ∧ (0 < -((m : ℝ)+1)*σ + ((i : ℝ)+1)*σ ↔ i < m) := by
  have he : -((m : ℝ)+1)*σ + ((i : ℝ)+1)*σ = ((m : ℝ) - i)*(-σ) := by ring
  rw [he, mul_pos_iff_of_pos_right (neg_pos.mpr hs), sub_pos, sub_pos, Nat.cast_lt]
  exact ⟨by linarith, Iff.rfl⟩

/-- The terminal model has exactly m+1 positive masses. Mutual
independence is unnecessary for this conclusion about the allocation. -/
theorem finite_pitmanYor_allocation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {σ : ℝ} (m : ℕ)
    (hm : ∀ i < m, Measurable (V i))
    (hl : ∀ i < m, P.map (V i) = betaMeasure (1-σ)
      (-((m : ℝ)+1)*σ + ((i : ℝ)+1)*σ)) :
    ∀ᵐ ω ∂P, let w := stickWeight (stopBreak m (fun i => V i ω)); HasSum w 1 ∧ (∀ i ≤ m, 0 < w i) ∧ (∀ i > m, w i = 0) := by
  have hv (i) : ∀ᵐ ω ∂P, i < m → V i ω ∈ Ioo 0 1 := by
    by_cases hi : i < m
    · have hh : ∀ᵐ x ∂P.map (V i),
        x ∈ Ioo 0 1 := by rw [hl i hi]; exact ae_beta_open_interval_mem_Ioo _ _
      exact (ae_of_ae_map (hm i hi).aemeasurable hh).mono fun _ h _ => h
    exact .of_forall fun _ h => (hi h).elim
  filter_upwards [ae_all_iff.mpr hv] with ω hω
  have ht := terminal_allocation m (v := fun i => V i ω) hω
  exact ⟨ht.1,ht.2.1,ht.2.2.1⟩

end NonparametricBayes

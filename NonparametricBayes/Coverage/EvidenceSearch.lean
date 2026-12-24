/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LabelLeakage

/-! # Any maximizing model inherits the oracle evidence bound
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14. Ties are harmless when the bound is simultaneous. The cost of the search is the total leakage over the searched labels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P]
    {ρ : ℕ → Measure X} [∀ j, IsProbabilityMeasure (ρ j)]
    {w : ℕ → Y → X → ℝ≥0∞} {A : ℕ → Set X}

/-- The label `k` maximizes the evidence over the finite set `S`. -/
def best (ρ : ℕ → Measure X) (w : ℕ → Y → X → ℝ≥0∞) (S : Finset ℕ) (y : Y) (k : ℕ) :=
  k ∈ S ∧ ∀ j ∈ S, evidence (ρ j) (w j) y ≤ evidence (ρ k) (w k) y

omit [MeasurableSpace Y] [∀ j, IsProbabilityMeasure (ρ j)] in
theorem search_transfer {b p : ℝ≥0∞} {S : Finset ℕ} {j k : ℕ} {y : Y}
    (h : best ρ w S y k) (hj : j ∈ S) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    (hd : b ≤ evidence (ρ j) (w j) y)
    (hf : evidence (ρ k) (w k) y < ∞) (ha : MeasurableSet (A k))
    (hp : p ≤ weightedUpdate (ρ k) (w k y) (ρ k) (A k)) :
    p*b ≤ portion (ρ k) (w k) (A k) y := by
  have hh := hd.trans (h.2 j hj)
  have he : (∫⁻ x, w k y x ∂ρ k) ∈ Ioo (0:ℝ≥0∞) ∞ := ⟨hb.1.trans_le hh,hf⟩
  rw [weightedUpdate_apply he ha,ENNReal.le_div_iff_mul_le (Or.inl he.1.ne') (Or.inl he.2.ne)] at hp
  exact (mul_le_mul' le_rfl hh).trans hp

theorem selected_leakage {b p : ℝ≥0∞} {S : Finset ℕ} {j : ℕ}
    (hj : j ∈ S) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞) (hp : p ∈ Ioo (0:ℝ≥0∞) ∞)
    (hm : ∀ i ∈ S, Measurable (Function.uncurry (w i)))
    (he : ∀ i ∈ S, ∀ x ∈ A i, (∫⁻ y, w i y x ∂P) ≤ 1)
    (ha : ∀ i ∈ S, MeasurableSet (A i))
    (hf : ∀ᵐ y ∂P, ∀ i ∈ S, evidence (ρ i) (w i) y < ∞) :
    P {y | ∃ k, best ρ w S y k ∧ p ≤ weightedUpdate (ρ k) (w k y) (ρ k) (A k)} ≤
      P {y | evidence (ρ j) (w j) y < b} + (∑ i ∈ S, ρ i (A i))/(p*b) := by
  have ht : p*b ∈ Ioo (0:ℝ≥0∞) ∞ := ⟨ENNReal.mul_pos hp.1.ne' hb.1.ne',ENNReal.mul_lt_top hp.2 hb.2⟩
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (search_cost (ρ := ρ) ht hm he ha)))
  filter_upwards [hf] with y hy h
  obtain ⟨k,hk,hu⟩ := h
  rcases lt_or_ge (evidence (ρ j) (w j) y) b with h₀|h₀
  · exact Or.inl h₀
  exact Or.inr ⟨k,hk.1,search_transfer hk hj hb h₀ (hy k hk.1) (ha k hk.1) hu⟩

end NonparametricBayes.SieveCoverage

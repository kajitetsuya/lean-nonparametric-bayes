/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveRecentering
public import NonparametricBayes.Coverage.LabelLeakage

/-! # Small-ball control after mixing posterior models
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 1, PDF pp. 11–12. The good labels are finite but the mixture can be countably infinite. Their total posterior weight is at most one. Every other label is charged once.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {Q : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (Q i)] {w : ℕ → ℝ≥0∞}

/-- The countable mixture of the measures `Q i` with weights `w i`. -/
def mix (w : ℕ → ℝ≥0∞) (Q : ℕ → Measure X) := Measure.sum fun i => w i • Q i

theorem isProbabilityMeasure_mix_weights (hw : ∑' i, w i = 1) : IsProbabilityMeasure (mix w Q) := by
  constructor
  rw [mix,Measure.sum_apply _ MeasurableSet.univ]
  simpa [smul_apply] using hw

theorem measure_mix_le (hw : ∑' i, w i = 1) {S : ℕ → Set X} {A : Set X}
    (hA : MeasurableSet A) {G : Set ℕ} {u : ℝ≥0∞}
    (h : ∀ i ∈ G, Q i (A ∩ S i) ≤ u) :
    mix w Q A ≤ u + ∑' i, w i*(if i ∈ G then Q i (S i)ᶜ else 1) := by
  have he (i) : w i*Q i A ≤ w i*u + w i*(if i ∈ G then Q i (S i)ᶜ else 1) := by
    rw [← mul_add]
    apply mul_le_mul' le_rfl
    split
    · rename_i hi
      have hh : A ⊆ A ∩ S i ∪ (S i)ᶜ := by
        intro x hx
        by_cases hs : x ∈ S i
        · exact Or.inl ⟨hx,hs⟩
        exact Or.inr hs
      exact (measure_mono hh).trans ((measure_union_le _ _).trans (add_le_add (h i hi) le_rfl))
    exact prob_le_one.trans le_add_self
  rw [mix,Measure.sum_apply _ hA]
  simp only [smul_apply,smul_eq_mul]
  refine (tsum_le_tsum he).trans_eq ?_
  rw [tsum_add,ENNReal.tsum_mul_right,hw,one_mul]

theorem retained_fraction_le {W S : Set X} {ρ : Measure X} (h : ρ W/2 ≤ ρ (W ∩ S)) :
    ρ W ≤ 2*ρ (W ∩ S) := by
  rw [mul_comm]
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h

theorem mass_after_trimming_le {A W S : Set X} {ρ : Measure X} {v : ℝ}
    (h : ρ W/2 ≤ ρ (W ∩ S)) (ha : ρ A ≤ ENNReal.ofReal (exp v)*ρ W) :
    ρ A ≤ ENNReal.ofReal (exp (v + log 2))*ρ (W ∩ S) := by
  rw [exp_add,exp_log zero_lt_two,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_ofNat,mul_assoc]
  exact ha.trans (mul_le_mul' le_rfl (retained_fraction_le h))

end NonparametricBayes.SieveCoverage

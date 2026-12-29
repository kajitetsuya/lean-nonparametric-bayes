/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SearchRow

/-! # Pointwise evidences for an entire finite search
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2, PDF p. 14. Every outcome in the truth support selects its own label. These are the raw atom probabilities relative to counting measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

attribute [local instance] isProbabilityMeasure_openUniform
variable {S : Finset ℕ} {n a : ℝ} {y j : ℕ}

/-- The probability of the outcome `y` under label `j` and coordinate `x` in the search
experiment. -/
def score (S : Finset ℕ) (hn : 1 ≤ n) (a : ℝ) (j y : ℕ) (x : ℝ) :=
  searchRow S hn a j x {y}

theorem score_eq_signal (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S)
    {x : ℝ} (hx : (j,x) ∉ reveal S a) :
    score S hn a j y x = signal n j x * (S.card:ℝ≥0∞)⁻¹ := by
  have he : 0 ≠ y := by rintro rfl;exact h hy
  rw [score,searchRow_eq,ite_eq_right hx,add_apply,smul_apply,smul_eq_mul,
      measure_tokenPrior_singleton_eq_inv_card hy]
  simp [he]

theorem score_le_inv_card (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S) (hj : j ≠ y) (x : ℝ) :
    score S hn a j y x ≤ (S.card:ℝ≥0∞)⁻¹ := by
  by_cases hx : (j,x) ∈ reveal S a
  · simp [score,searchRow_eq,hx,hj]
  rw [score_eq_signal hn h hy hx]
  exact mul_le_of_le_one_left zero_le (ordinary_le (zero_le_one.trans hn) _ _)

theorem token_integral_le (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S) (hj : j ≠ y) :
    evidence openUniform (score S hn a j) y ≤ (S.card:ℝ≥0∞)⁻¹ := by
  exact (lintegral_mono (score_le_inv_card hn h hy hj)).trans_eq (by simp)

theorem measure_openUniform_Ioo_eq (ha : a ≤ 1) :
    openUniform (Ioo (1-a) 1) = ENNReal.ofReal a := by
  rw [openUniform,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo (sub_nonneg.mpr ha) le_rfl),
    Real.volume_Ioo,sub_sub_cancel]

theorem token_part_eq (hn : 1 ≤ n) (hy : y ∈ S) (ha : a ≤ 1) :
    portion openUniform (score S hn a y) (Ioo (1-a) 1) y = ENNReal.ofReal a := by
  unfold portion
  rw [setLIntegral_congr_fun (g := fun _ => 1) measurableSet_Ioo
    (fun x hx => by
      have ht : (y,x) ∈ reveal S a := ⟨hy,hx⟩
      simp [score,searchRow_eq,ht]),setLIntegral_const,one_mul,measure_openUniform_Ioo_eq ha]

theorem best_openUniform_iff (hn : 1 ≤ n) (h : 0 ∉ S) (hy : y ∈ S) (ha : a ≤ 1)
    {T : Finset ℕ} (ht : y ∈ T) (hg : (S.card:ℝ≥0∞)⁻¹ < ENNReal.ofReal a) :
    ∀ k, best (fun _ => openUniform) (score S hn a) T y k ↔ k = y := by
  have hp : (S.card:ℝ≥0∞)⁻¹ < evidence openUniform (score S hn a y) y :=
    hg.trans_le ((token_part_eq hn hy ha).symm.trans_le (setLIntegral_le_lintegral _ _))
  intro k
  constructor
  · intro hk
    by_contra he
    exact hp.not_ge ((hk.2 y ht).trans (token_integral_le hn h hy he))
  rintro rfl
  refine ⟨ht,fun j _ => ?_⟩
  by_cases he : j = k
  · rw [he]
  exact (token_integral_le hn h hy he).trans hp.le

end NonparametricBayes.SieveCoverage

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ForestEntropy

/-! # One forest code in empirical and population regression
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4. Apply these bounds at the two different
radii in fixed_risk and randomDesign_posterior_risk_le.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {Θ X J : Type*} [Fintype J] {k t : ℕ} {M b δ r H : ℝ}
    {S : Set Θ} {v : Θ → ℝ}

theorem slot_square_le {x y δ : ℝ} (h : |x-y| ≤ δ) : (x-y)^2 ≤ δ^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem Routed.hasCells_designSum_add_sq_sub {n : ℕ} {q : Θ → Fin n → ℝ}
    {route : J → Fin t → Fin n → Fin k}
    (hq : Routed S q v route M b) (hd : 0 < δ)
    (hc : (codeCount J k M b δ:ℝ) ≤ exp H)
    (hr : n*((t*δ)^2+4*δ^2) ≤ r) :
    HasCells S (fun θ η => designSum (q θ) (q η)+4*n*(v θ-v η)^2) r H := by
  refine hq.hasCells_cells hd hc ?_
  intro θ _ η _ hu hv
  have he : designSum (q θ) (q η) ≤ n*(t*δ)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (t*δ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← neg_sub,neg_sq]
        exact slot_square_le (hu i)
      _ = _ := by simp
  linarith [mul_le_mul_of_nonneg_left (slot_square_le hv) (Nat.cast_nonneg (α := ℝ) n)]

theorem Routed.hasCells_populationGap [MeasurableSpace X] {G : Measure X} [IsProbabilityMeasure G]
    {q : Θ → X → ℝ} {route : J → Fin t → X → Fin k}
    (hq : Routed S q v route M b) (hd : 0 < δ)
    (hc : (codeCount J k M b δ:ℝ) ≤ exp H)
    (hr : (t*δ)^2+4*δ^2 ≤ r) :
    HasCells S (populationGap G q v) r H := by
  refine hq.hasCells_cells hd hc ?_
  intro θ _ η _ hu hv
  apply le_trans _ hr
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (slot_square_le hv) (by norm_num))
  unfold designError
  by_cases hi : Integrable (fun x => (q θ x - q η x)^2) G
  · have he := integral_mono hi (integrable_const ((t*δ)^2)) (fun i => slot_square_le (hu i))
    simpa using he
  rw [integral_undef hi]
  positivity

end NonparametricBayes.RegressionTree

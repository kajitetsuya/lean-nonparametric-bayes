/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.GridProjection
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Measurable order statistics and empirical ranks with ties
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The threshold set in a sorted row is a prefix even when not all prefix lengths can occur.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n : ℕ}

def ordered (x : Fin n → ℝ) := x ∘ Tuple.sort x
def countAt (x : Fin n → ℝ) (t : ℝ) :=
  (Finset.univ.filter (fun i => x i ≤ t)).card

def rankAt (x : Fin n → ℝ) (t : ℝ) : Rank n :=
  ⟨countAt x t,Nat.lt_succ_of_le (by
    simpa [countAt] using Finset.card_le_univ (Finset.univ.filter (fun i => x i ≤ t)))⟩

/-- The empirical cdf of the sample `x` at `t`, with values in the unit interval. -/
def empiricalCdf (x : Fin n → ℝ) (t : ℝ) := atRank n (rankAt x t)

theorem countAt_ordered_eq (x : Fin n → ℝ) (t : ℝ) : countAt (ordered x) t = countAt x t := by
  unfold countAt
  rw [Finset.card_filter,Finset.card_filter]
  exact Equiv.sum_comp (Tuple.sort x) (fun i => if x i ≤ t then (1:ℕ) else 0)

theorem ordered_le_iff_val_lt_val_rankAt (x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ordered x i ≤ t ↔ i.val < (rankAt x t).val := by
  change _ ↔ i.val < countAt x t
  rw [← countAt_ordered_eq]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).symm

theorem countAt_measurable (n : ℕ) (t : ℝ) : Measurable (fun x : Fin n → ℝ => countAt x t) := by
  simp only [countAt,Finset.card_filter]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
    measurable_const measurable_const

theorem ordered_measurable (n : ℕ) : Measurable (ordered (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_of_Iic
  intro t
  have h : (fun x : Fin n → ℝ => ordered x i) ⁻¹' Iic t =
      (fun x : Fin n → ℝ => countAt x t) ⁻¹' Ioi i.val :=
        Set.ext fun x => ordered_le_iff_val_lt_val_rankAt x t i
  rw [h]
  exact countAt_measurable _ _ measurableSet_Ioi

theorem empiricalCdf_eq (x : Fin n → ℝ) (t : ℝ) :
    (empiricalCdf x t : ℝ) = (∑ i, if x i ≤ t then (1:ℝ) else 0)/n := by
  change ((countAt x t:ℕ):ℝ)/n = _
  rw [Finset.sum_boole]
  rfl

end NonparametricBayes.KieferCoupling

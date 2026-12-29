/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DirichletRisk
public import NonparametricBayes.Dirichlet.DirichletConjugacy

/-! # Routed observations in a binary tree
GV (2017), §3.7 pp. 49–50 and Theorem 7.16, p. 175.
An observation contributes to exactly the splits it visits.
Repetitions have their full multiplicity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace NonparametricBayes

def routedLabels {n : ℕ} (y : Fin n → ℕ → Bool) (l : List Bool) : List Bool :=
  (List.ofFn y).filterMap (fun x =>
    if pathNode x l.length = l then some (x l.length) else none)

def visits {n : ℕ} (y : Fin n → ℕ → Bool) (l : List Bool) : ℝ :=
  ∑ i, (binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) (y i)

def updatedSplit {n : ℕ} (a : ℕ → ℝ≥0) (y : Fin n → ℕ → Bool) (l : List Bool) (i : Bool) :=
  a l.length + ((routedLabels y l).count i : ℝ≥0)

theorem count_routedLabels_eq_visits {n : ℕ} (y : Fin n → ℕ → Bool) (l : List Bool) (b : Bool) :
    ((routedLabels y l).count b : ℝ) = visits y (b::l) := by
  induction n with
  | zero => simp [routedLabels,visits]
  | succ k ih =>
    let z := fun i : Fin k => y i.succ
    have he : visits y (b::l) =
        (binaryCell (b::l)).indicator (1 : (ℕ → Bool) → ℝ) (y 0) + visits z (b::l) :=
      Fin.sum_univ_succ _
    rw [he,← ih z,routedLabels,List.ofFn_succ,List.filterMap_cons]
    by_cases hl : pathNode (y 0) l.length = l
    · by_cases hb : y 0 l.length = b
      · simp [hl,hb,binaryCell,pathNode,routedLabels,z,add_comm]
      simp [hl,hb,binaryCell,pathNode,routedLabels,z]
    simp [hl,binaryCell,pathNode,routedLabels,z]

theorem visits_add {n : ℕ} (y : Fin n → ℕ → Bool) (l : List Bool) :
    visits y (false::l) + visits y (true::l) = visits y l := by
  rw [visits,visits,visits,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : y i l.length <;> by_cases hl : y i ∈ binaryCell l <;> simp [binaryCell_cons,he,hl]

theorem visits_nonneg {n : ℕ} (y : Fin n → ℕ → Bool) (l : List Bool) : 0 ≤ visits y l := by
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases h : y i ∈ binaryCell l <;> simp [h]

theorem updatedSplit_total_eq {n : ℕ} (a : ℕ → ℝ≥0) (y : Fin n → ℕ → Bool) (l : List Bool) :
    ((∑ i, updatedSplit a y l i : ℝ≥0) : ℝ) = 2*(a l.length:ℝ) + visits y l := by
  rw [Fintype.sum_bool]
  simp only [updatedSplit,NNReal.coe_add,NNReal.coe_natCast,count_routedLabels_eq_visits]
  linarith [visits_add y l]

theorem visits_eq_sum_range (x : ℕ → ℕ → Bool) (n : ℕ) (l : List Bool) :
    visits (prefixSample n x) l =
      ∑ i ∈ Finset.range n, (binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) (x i) :=
  Fin.sum_univ_eq_sum_range (fun i => (binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) (x i)) n

theorem regularized_split_eq (P : Measure (ℕ → Bool)) (x : ℕ → ℕ → Bool)
    (n : ℕ) (l : List Bool) (a : ℝ) :
    regularizedAverage (splitNoise P l) ((binaryCell l).indicator 1) a n x =
      (visits (prefixSample n x) (false::l) - binaryTransition P l * visits (prefixSample n x) l) /
        (2*a + visits (prefixSample n x) l) := by
  simp only
      [regularizedAverage,splitNoise,visitError,visits_eq_sum_range,Finset.sum_sub_distrib,
        Finset.mul_sum]

end NonparametricBayes

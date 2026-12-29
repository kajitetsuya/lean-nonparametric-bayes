/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import NonparametricBayes.Selection.LayerBudget

/-! # Balancing weighted split counts
Jeong and Ročková, arXiv:2008.06620v5, Definitions 9–10, PDF pp. 18–19 and (16), p. 40.
Only a minimum-coordinate choice is required. Ties can be resolved
arbitrarily. Work in weighted units throughout.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The common weighted resolution `L / ∑ (a j)⁻¹` for `L` splits. -/
def bandwidth (a : I → ℝ) (L : ℕ) := (L:ℝ)/(∑ j, (a j)⁻¹)

/-- The split counts `m` add up to `L`, and the weighted counts `a j * m j` are balanced up to one
split. -/
def Counts (a : I → ℝ) (L : ℕ) (m : I → ℕ) :=
  (∑ j, m j) = L ∧ ∀ i j, a i*m i ≤ a j*m j + 1

omit [Nonempty I] in
theorem counts_zero (a : I → ℝ) : Counts a 0 (fun _ => 0) := by simp [Counts]

omit [Nonempty I] in
theorem Counts.step {a : I → ℝ} {m : I → ℕ} {L : ℕ} (h : Counts a L m)
    (ha : ∀ i, a i ∈ Ioc (0:ℝ) 1) (i : I) (hi : ∀ j, a i*m i ≤ a j*m j) :
    Counts a (L+1) (fun j => m j + if j = i then 1 else 0) := by
  constructor
  · simp [Finset.sum_add_distrib,h.1]
  intro j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k;simp
    simp only [hk,ite_true,ite_false,Nat.cast_add,Nat.cast_one,add_zero]
    linarith [hi k,(ha i).2]
  by_cases hk : k = i
  · subst k
    simp only [hj,ite_true,ite_false,Nat.cast_add,Nat.cast_one,add_zero]
    linarith [h.2 j i,(ha i).1]
  simpa [hj,hk] using h.2 j k

theorem greedy_exists (a : I → ℝ) (ha : ∀ i, a i ∈ Ioc (0:ℝ) 1) (L : ℕ) :
    ∃ m, Counts a L m := by
  induction L with
  | zero => exact ⟨_,counts_zero _⟩
  | succ L ih =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => a j * (m j:ℝ))
      Finset.univ_nonempty
    exact ⟨_,h.step ha i (fun j => hi j (Finset.mem_univ _))⟩

theorem Counts.bandwidth_sub_one_le {a : I → ℝ} {m : I → ℕ} {L : ℕ} (h : Counts a L m)
    (ha : ∀ i, 0 < a i) (i : I) : bandwidth a L - 1 ≤ a i*m i := by
  have hp : 0 < ∑ j, (a j)⁻¹ := Finset.sum_pos (fun j _ => inv_pos.mpr (ha j)) Finset.univ_nonempty
  rw [sub_le_iff_le_add,bandwidth,div_le_iff₀ hp,← h.1,Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (ha j),mul_comm]
  exact h.2 j i

theorem Counts.diameter_le {a : I → ℝ} {m : I → ℕ} {L : ℕ} (h : Counts a L m)
    (ha : ∀ i, a i ∈ Ioc (0:ℝ) 1) {C : ℝ} (hc : 1 ≤ C)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, d i ≤ C*(2:ℝ)^(-(m i:ℝ))) :
    (∑ i, d i ^ a i) ≤ Fintype.card I * (2*C*(2:ℝ)^(-bandwidth a L)) := by
  have he (i) : d i^a i ≤ 2*C*(2:ℝ)^(-bandwidth a L) := by
    have hp := (ha i).1
    have hC := zero_lt_one.trans_le hc
    refine (rpow_le_rpow (hd i) (hw i) hp.le).trans ?_
    rw [mul_rpow hC.le (by positivity),← rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm 2,
      mul_assoc C]
    have hu : C^a i ≤ C := by simpa using rpow_le_rpow_of_exponent_le hc (ha i).2
    refine mul_le_mul hu ?_ (by positivity) hC.le
    have hx : -(m i:ℝ)*a i ≤ 1+
        -bandwidth a L := by linarith [h.bandwidth_sub_one_le (fun j => (ha j).1) i]
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx).trans_eq
      (by rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one])
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

end NonparametricBayes.RegressionTree

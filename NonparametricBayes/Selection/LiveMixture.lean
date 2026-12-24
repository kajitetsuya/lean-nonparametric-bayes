/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ComponentMass
public import NonparametricBayes.Selection.ShiftOverlap

/-! # The likelihood of the moving block
Han, arXiv:1704.07513v3, Theorem 2.3, PDF pp. 7–8. For N ≥ exp(n), the second moment
of the uniform mixture likelihood under the truth is at most two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

attribute [local instance] shiftLaw_probability

variable {N : ℕ} {n : ℝ}

def alternative (N : ℕ) (n : ℝ) (i : Fin N) := shift N n (live N i)

def average (N : ℕ) (n : ℝ) := shiftLikelihoodSum (fun _ : Fin N => (N:ℝ)⁻¹) (alternative N n)

theorem shift_null (N : ℕ) (n : ℝ) : shift N n 0 = 0 := by
  funext i
  cases i <;> simp [shift]

theorem truth_law (N : ℕ) (n : ℝ) : sample N n 0 = shiftLaw 0 := by rw [sample,shift_null]

theorem live_shift (i : Fin N) (j : Option (Fin N)) :
    alternative N n i j = if j = some i then √n else 0 := by
  cases j with
  | none =>
    simp only [alternative,shift,Option.elim,live_norm]
    simp [live,spike]
  | some j => simp [alternative,shift,live_block]

theorem orthogonal (hn : 0 ≤ n) (i j : Fin N) :
    projection (alternative N n i) (alternative N n j) = if i = j then n else 0 := by
  unfold projection
  simp only [live_shift,ite_mul,zero_mul]
  simp [mul_ite,sq_sqrt hn,← sq]

theorem average_eq (x : Row N) :
    average N n x = (∑ i, exp (shiftScore (alternative N n i) x))/N := by
  unfold average shiftLikelihoodSum
  rw [← Finset.mul_sum,div_eq_inv_mul]

theorem average_pos (hN : 0 < N) (x : Row N) : 0 < average N n x := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  rw [average_eq]
  exact div_pos (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) (by positivity)

theorem average_mean (hN : 0 < N) (n : ℝ) :
    Integrable (average N n) (shiftLaw 0) ∧ (∫ x, average N n x ∂shiftLaw 0) = 1 := by
  obtain ⟨hi,he⟩ := shiftAverage_mean (fun _ => (N:ℝ)⁻¹) (alternative N n)
  refine ⟨hi,he.trans ?_⟩
  simp [nsmul_eq_mul,ne_of_gt hN]

theorem average_second (hN : 0 < N) (hn : 0 ≤ n) :
    Integrable (fun x => (average N n x)^2) (shiftLaw 0) ∧
    (∫ x, (average N n x)^2 ∂shiftLaw 0) = 1 + (exp n-1)/N := by
  obtain ⟨hi,he⟩ := shiftAverage_square (fun _ => (N:ℝ)⁻¹) (alternative N n)
  refine ⟨hi,he.trans ?_⟩
  have ha (i j : Fin N) : exp (projection (alternative N n i) (alternative N n j)) =
      1+(if j = i then exp n-1 else 0) := by
    rw [orthogonal hn]
    by_cases h : j = i
    · subst j;simp
    simp [h,Ne.symm h]
  simp_rw [ha,← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  field_simp

theorem second_le (hN : 0 < N) (hn : 0 ≤ n) (he : exp n ≤ N) :
    (∫ x, (average N n x)^2 ∂shiftLaw 0) ≤ 2 := by
  rw [(average_second hN hn).2]
  have h : (exp n-1)/N ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

end NonparametricBayes.LatticeCounterexample

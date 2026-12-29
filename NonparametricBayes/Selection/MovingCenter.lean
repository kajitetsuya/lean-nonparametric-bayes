/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SignalPosterior

/-! # Coordinate means on the fixed signal space
Han, arXiv:1704.07513v3, Theorem 2.3(3), PDF p. 8. Every posterior mean belongs to
the fixed subspace of eventually zero sequences.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

variable {N : ℕ} {p n : ℝ}

/-- The coordinatewise posterior mean of the signal. -/
def center (p n : ℝ) (x : Row N) : Signal :=
  (∫ f, f.1 ∂posterior p n x, fun j => ∫ f, f.2 j ∂posterior p n x)

theorem fst_center_eq_binaryWeight (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N) :
    (center p n x).1 = binaryWeight p (average N n x) :=
  integral_posterior_eq_binaryWeight hp hu n x (g := Prod.fst) rfl (fun _ => rfl)

theorem snd_center_eq (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N) (j : ℕ) :
    (center p n x).2 j =
      (p*((∑ i : Fin N, (live N i).2 j * like n x (live N i))/N))/(1-p+p*average N n x) := by
  have he : (center p n x).2 j =
      (∫ f, f.2 j * like n x f ∂prior N p)/(∫ f, like n x f ∂prior N p) :=
    integral_atomTilt_eq _ (allocation_nonneg _ hp hu) (like_nonneg _ _) (fun f => f.2 j)
  rw [he,evidence_eq hp hu,prior_integral N hp hu]
  simp

theorem center_support (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N) (j : ℕ)
    (hj : 2*N ≤ j) : (center p n x).2 j = 0 := by
  have hz (i : Fin N) : (live N i).2 j = 0 := ite_eq_right (by omega : j ≠ N+i.val)
  rw [snd_center_eq hp hu]
  simp [hz]

theorem center_measurable (N : ℕ) (n : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Measurable (fun x : Row N => center p n x) := by
  have hm (f) : Measurable fun x : Row N => like n x f :=
    ((score_measurable N n).comp (show Measurable (fun x : Row N => (x,f)) from measurable_prodMk_right)).exp
  have ha : Measurable (average N n) := by
    unfold average shiftLikelihoodSum shiftScore
    fun_prop
  have h₁ : Measurable (fun x : Row N => (center p n x).1) := by
    simp_rw [fst_center_eq_binaryWeight hp hu,binaryWeight]
    fun_prop
  have h₂ : Measurable (fun x : Row N => (center p n x).2) := by
    apply Measurable.of_eval
    intro j
    simp_rw [snd_center_eq hp hu]
    fun_prop
  exact h₁.prodMk h₂

theorem snd_center_mem_Icc_zero (hN : 0 < N) (hp : 1/2 ≤ p) (hu : p ≤ 1)
    (n : ℝ) (x : Row N) (j : ℕ) : (center p n x).2 j ∈ Icc (0:ℝ) 1 := by
  have hp' : 0 < p := by linarith
  have he : 0 < 1-p+p*average N n x := by linarith [mul_pos hp' (average_pos (n := n) hN x)]
  rw [snd_center_eq hp'.le hu]
  have aux (i : Fin N) : (live N i).2 j * like n x (live N i) ∈ Icc 0 (like n x (live N i)) := by
    have hh := like_nonneg n x (live N i)
    by_cases h : j = N+i.val <;> simp [live,spike,h] at hh ⊢ <;> exact hh
  constructor
  · exact div_nonneg (mul_nonneg hp'.le (div_nonneg
      (Finset.sum_nonneg fun i _ => (aux i).1) (by positivity))) he.le
  apply (div_le_one he).mpr
  refine le_trans ?_ (show p*average N n x ≤ 1-p+p*average N n x by linarith)
  rw [average_eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => (aux i).2) (by positivity)) hp'.le

theorem center_bounds (hN : 0 < N) (hp : 1/2 ≤ p) (hu : p ≤ 1)
    (n : ℝ) (x : Row N) :
    (binaryWeight p (average N n x))^2 ≤ (loss N (center p n x) 0)^2 ∧
    (loss N (center p n x) 0)^2 ≤ 2+2*(N:ℝ) := by
  have hb := binaryWeight_bounds hp hu (average_pos (n := n) hN x)
  have hd : ‖block N (center p n x)‖^2 ≤ N := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hr : (∑ _i : Fin N, (1:ℝ)) = N := by simp
    refine le_trans (Finset.sum_le_sum ?_) hr.le
    intro i _
    have h := snd_center_mem_Icc_zero hN hp hu n x (N+i.val)
    change ((center p n x).2 (N+i.val))^2 ≤ 1
    nlinarith [h.1,h.2]
  rw [loss,map_zero,sub_zero,Prod.fst_zero,sub_zero,fst_center_eq_binaryWeight (by linarith) hu,
    abs_of_nonneg hb.1]
  constructor
  · exact pow_le_pow_left₀ hb.1 (le_add_of_nonneg_right (norm_nonneg _)) _
  nlinarith [hb.1,hb.2.1,sq_nonneg (binaryWeight p (average N n x) - ‖block N (center p n x)‖)]

end NonparametricBayes.LatticeCounterexample

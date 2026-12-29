/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralMoments

/-! # One observation replacement under a trace
Rosa, arXiv:2512.20503v1, Theorem 2. Compare empirical sums Y and Y' after replacing
one summand U by its independent copy V. This step is pointwise.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V Y Z S : Matrix ι ι ℝ} {R : ℝ}

def work (U V Y : Matrix ι ι ℝ) (k : ℕ) := trace ((U-V)*Y^(2*k+1))
def charge (U V Y : Matrix ι ι ℝ) (k : ℕ) := trace (U*Y^(2*k)) + trace (V*Y^(2*k))
def factor (R : ℝ) (k : ℕ) := (↑(2*k+1:ℕ):ℝ) * (2*R)

theorem work_add_work_le_factor (hu : U.IsHermitian) (hv : V.IsHermitian)
    (hU : (R • U-U^2).PosSemidef) (hV : (R • V-V^2).PosSemidef)
    (hy : Y.IsHermitian) (hz : Z.IsHermitian) (he : Y-Z = U-V) (k : ℕ) :
    work U V Y k + work V U Z k ≤ factor R k * (charge U V Y k + charge V U Z k) := by
  have h := trace_difference_le hy hz k
  rw [he,Matrix.mul_sub,Matrix.mul_add,trace_sub,trace_add] at h
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (paired_squares_le hu hv hU hV hy k) (paired_squares_le hu hv hU hV hz k))
    (Nat.cast_nonneg (α := ℝ) (2*k+1))
  unfold work charge factor
  rw [show V-U = -(U-V) by abel,Matrix.neg_mul,trace_neg]
  linarith

theorem work_centered_eq (U V S Y : Matrix ι ι ℝ) (k : ℕ) :
    work U V Y k = work U S Y k-work V S Y k := by
  unfold work
  simp only [Matrix.sub_mul,trace_sub]
  ring

variable {N : Type*} [Fintype N]

theorem work_sum (U : N → Matrix ι ι ℝ) (S : Matrix ι ι ℝ)
    (he : Y = ∑ i, (U i-S)) (k : ℕ) :
    ∑ i, work (U i) S Y k = trace (Y^(2*k+2)) := by
  unfold work
  rw [← trace_sum,← Finset.sum_mul,← he,pow_succ' Y (2*k+1)]

theorem charge_sum (U : N → Matrix ι ι ℝ) (S : Matrix ι ι ℝ)
    (he : Y = ∑ i, (U i-S)) (k : ℕ) :
    ∑ i, charge (U i) S Y k =
      trace (Y^(2*k+1))+2*(Fintype.card N:ℝ)*trace (S*Y^(2*k)) := by
  have h : ∑ i, trace ((U i-S)*Y^(2*k)) = trace (Y^(2*k+1)) := by
    rw [← trace_sum,← Finset.sum_mul,← he,pow_succ']
  simp only [Matrix.sub_mul,trace_sub,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  unfold charge
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith

end NonparametricBayes.EmpiricalGram

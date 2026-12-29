/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ReplacementTrace

/-! # Closing the even trace recurrence without induction
Rosa, arXiv:2512.20503v1, Theorem 2. A deterministic estimate leaves just the
current moment on the right. Only an upper bound on the mean
matrix is needed, allowing singular population matrices.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix
variable {ι N : Type*} [Fintype ι] [DecidableEq ι] [Fintype N]
    {U : N → Matrix ι ι ℝ} {Y S : Matrix ι ι ℝ} {t s : ℝ}

def high (Y : Matrix ι ι ℝ) (k : ℕ) := trace (Y^(2*k+2))

theorem trace_envelope_le (hy : Y.IsHermitian) (ht : 0 < t)
    (he : Y = ∑ i, (U i-S)) (hs : 0 ≤ s)
    (hS : (s • (1 : Matrix ι ι ℝ)-S).PosSemidef) (k : ℕ) :
    t^2 * (∑ i, charge (U i) S Y k) ≤
      (t+2*(Fintype.card N:ℝ)*s)*((Fintype.card ι:ℝ)*t^(2*k+2) + high Y k) := by
  rw [charge_sum U S he]
  have hd := trace_dominated_le hS hy k
  rw [Matrix.one_mul] at hd
  obtain ⟨h₁,h₂⟩ := moment_bounds hy ht k
  have h₃ := (mul_le_mul_of_nonneg_left hd (sq_nonneg t)).trans
    ((show t^2*(s*trace (Y^(2*k))) = s*(t^2*trace (Y^(2*k))) by ring).trans_le
      (mul_le_mul_of_nonneg_left h₂ hs))
  unfold high
  linarith [mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (Fintype.card N))]

theorem close_moment_le {M F c T : ℝ} (hm : 0 ≤ M) (hf : 0 ≤ F) (ht : 0 < T)
    (h : T*M ≤ c*(F+M)) (hc : 2*c ≤ T) : M ≤ F := by
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_right hc (add_nonneg hf hm)]

end NonparametricBayes.EmpiricalGram

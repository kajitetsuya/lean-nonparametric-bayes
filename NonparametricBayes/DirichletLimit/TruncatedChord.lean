/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.DyadicLaw

/-! # Uniform comparison on any positive half-length prefix
Ray and van der Vaart, EJS 15 (2021), Theorem 2, p. 2228. The bridge is evaluated at empirical ranks, including the two boundary ranks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n N : ℕ}

def discrepancy (g : Rank n → ℝ) (p : Fin n → ℝ) (k : Rank n) :=
  |(n:ℝ)*massTo p k.val-k.val-g k|

theorem fraction_le (hn : 0 < n) (k : Rank n) :
    fraction k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)

theorem discrepancy_le (hn : 0 < n) (h : n ≤ N) (hN : N ≤ n+n)
    {p : Fin N → ℝ} {g : Rank N → ℝ} {E : ℝ}
    (hp : OnFace (fun _ => 1) p) (hc : Controlled p g E) (k : Rank n) :
    discrepancy (project h g) (restrictWeights h p) k ≤ 3088*E := by
  have hL : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le h
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hs : 1/2 ≤ fraction (endpoint h) := by
    change 1/2 ≤ (n:ℝ)/N
    rw [le_div_iff₀ hL]
    have hh : (N:ℝ) ≤ n+n := by exact_mod_cast hN
    linarith
  have ht : fraction (embedded h k) ≤ fraction (endpoint h) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hL.le
  have hq := massTo_pos hn h hp
  have hu := (hc.2 (embedded h k)).rescale_le (hc.2 (endpoint h)) hL hs ht hq
    (massTo_mono (fun i => (hp.2 i).1) hk)
  have h₁ : (N:ℝ)*fraction (endpoint h) = n := mul_div_cancel₀ _ hL.ne'
  have h₂ : (N:ℝ)*fraction (embedded h k) = k.val := mul_div_cancel₀ _ hL.ne'
  have h₃ : fraction (embedded h k)/fraction (endpoint h) = fraction k := by
    change ((k.val:ℝ)/N)/(n/N) = _
    unfold fraction
    field_simp
  rw [h₁,h₂,h₃] at hu
  rw [discrepancy,massTo_restrict_eq h p hk]
  exact hu

def crossing (n : ℕ) (r : ℝ) :=
  {z : (Rank n → ℝ) × (Fin n → ℝ) | ∃ k, r ≤ discrepancy z.1 z.2 k}

theorem measurableSet_crossing (n : ℕ) (r : ℝ) : MeasurableSet (crossing n r) := by
  rw [crossing,ofPred_exists]
  refine MeasurableSet.iUnion fun k => measurableSet_le measurable_const ?_
  unfold discrepancy
  have hm := massTo_measurable (n := n) k.val
  fun_prop

theorem depth_bound_le (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ):ℝ) ≤ (2/log 2)*log n := by
  have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hh : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast h
  have hl := log_le_log (by positivity) hh
  rw [log_pow] at hl
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,Nat.cast_add,Nat.cast_one]
  linarith

end NonparametricBayes.KieferCoupling

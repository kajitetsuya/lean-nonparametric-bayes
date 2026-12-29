/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RareEvents
public import NonparametricBayes.DirichletLimit.TruncatedChord

/-! # Dyadic maximal bounds and the iterated-logarithm scale
GV (2017), Theorem 12.5, pp. 366–367, The maximal tail needs an eventual bound only. The argument does not use an exact law of the iterated logarithm.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology

def depth (n : ℕ) := Nat.log 2 n + 1
def loglog (n : ℕ) := log (log n)
/-- The iterated-logarithm scale `√(log log n) / √n`. -/
def frequency (n : ℕ) := √(loglog n)/√n

theorem depth_le (n : ℕ) : n ≤ 2^depth n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

theorem depth_upper_le {n : ℕ} (hn : 0 < n) : 2^depth n ≤ n+n := by
  rw [depth,pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_log_le_self 2 hn.ne') (Nat.pow_log_le_self 2 hn.ne')

theorem depth_tendsto : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k:ℕ)] with n hn
  have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  exact le_of_not_gt fun hk => (not_lt_of_ge hn) (h.trans_le
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) hk.le))

theorem loglog_tendsto : Tendsto loglog atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_sqrt_log_depth_le :
    ∀ᶠ n : ℕ in atTop, √(log (depth n)) ≤ 2*√(loglog n) := by
  filter_upwards [eventually_ge_atTop 2,loglog_tendsto.eventually
    (eventually_ge_atTop (log (2/log 2))),loglog_tendsto.eventually
    (eventually_ge_atTop 1)] with n hn h₁ h₂
  have he := log_le_log (by positivity) (depth_bound_le n hn)
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  rw [log_mul (by positivity) (log_pos hp).ne'] at he
  rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by linarith : 0 ≤ loglog n)]
  unfold loglog depth at *
  linarith

theorem eventually_depth_scale_le {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      √((2^depth n:ℕ):ℝ)*(C+√(log (depth n))) ≤
        n*(2*(C+2)*frequency n) := by
  filter_upwards [eventually_sqrt_log_depth_le,loglog_tendsto.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with n hn h₁ hp
  have hx : 1 ≤ √(loglog n) := by
    simpa using sqrt_le_sqrt h₁
  have he : √((2^depth n:ℕ):ℝ) ≤ 2*√(n:ℝ) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    have ht : ((2^depth n:ℕ):ℝ) ≤ n+n := by exact_mod_cast depth_upper_le hp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy : C+√(log (depth n)) ≤ (C+2)*√(loglog n) := by nlinarith
  refine (mul_le_mul he hy (by positivity) (by positivity)).trans_eq ?_
  unfold frequency
  field_simp
  rw [sq_sqrt (by positivity)]

end NonparametricBayes.KieferCoupling

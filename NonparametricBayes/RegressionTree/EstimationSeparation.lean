/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ProjectiveEntropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Countably many fixed-multiplier exceptions
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4, PDF pp. 27 and 35. A continuum of
experiments with a quadratic information bound cannot admit
fixed-multiplier contraction at parametric resolution everywhere.
No common prior or joint measurability in the truth is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open InformationTheory
open scoped Topology

theorem exists_separation_level (B : ℝ) (hb : 0 ≤ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ {X : Type*} [MeasurableSpace X]
      (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (S : Set X), MeasurableSet S → klDiv P Q ≤ ENNReal.ofReal B →
      P Sᶜ ≤ δ → δ < Q S := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(B+2))
  let d := (1:ℝ)/2*exp (-(k:ℝ))
  have hd : 0 < d := by unfold d;positivity
  have hu : d ≤ 1/2 := by
    unfold d
    exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by simp))
  refine ⟨ENNReal.ofReal d,ENNReal.ofReal_pos.mpr hd,?_⟩
  intro X _ P Q _ _ S hs he hp
  by_contra! hq
  have hm : ENNReal.ofReal (1/2) ≤ P S := by
    have hh : ENNReal.ofReal (1/2)+ENNReal.ofReal (1/2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hc := (measure_add_measure_compl (μ := P) hs).trans measure_univ
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    rw [hh,← hc,add_comm (P S)]
    exact add_le_add (hp.trans (ENNReal.ofReal_le_ofReal hu)) le_rfl
  have hh := ((mul_le_mul' le_rfl hm).trans (measure_le_klDiv (P := P) (Q := Q) S hs k)).trans
    (add_le_add he (add_le_add le_rfl (mul_le_mul' le_rfl hq)))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_add hb (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  have hz : exp k*d = 1/2 := by
    unfold d
    rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
  linarith

theorem exists_size {u v : ℝ} (hu : u ≠ v) {m : ℕ}
    (hd : |u-v| *(m+1:ℝ) < 1) (K : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ 2*(K:ℝ) < √(n:ℝ)*|u-v| ∧
      (n:ℝ)*(u-v)^2 ≤ (2*(K:ℝ)+1)^2+1 := by
  let d := |u-v|
  have hp : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hu)
  have hv : d ≤ 1 := by
    change d*(m+1:ℝ) < 1 at hd
    nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) m)]
  let a := (2*(K:ℝ)+1)^2
  let n := ⌈a/d^2⌉₊
  have ha : 1 ≤ a := one_le_pow₀ (by simp)
  have he : a ≤ (n:ℝ)*d^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hs : (m:ℝ)*d^2 < 1 := by
    change d*(m+1:ℝ) < 1 at hd
    have hm : (m:ℝ)*d < 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right hm hp]
  have hn : (m:ℝ) ≤ n := le_of_mul_le_mul_right (hs.le.trans (ha.trans he)) (by positivity)
  refine ⟨n,by exact_mod_cast hn,?_,?_⟩
  · change 2*(K:ℝ) < √(n:ℝ)*d
    have hx : (2*(K:ℝ))^2 < (√(n:ℝ)*d)^2 := by
      rw [mul_pow (√(n:ℝ)),sq_sqrt (by positivity)]
      unfold a at he
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith [show 0 ≤ √(n:ℝ)*d by positivity,Nat.cast_nonneg (α := ℝ) K]
  have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ a/d^2))
    (by positivity : 0 < d^2)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hh
  change (n:ℝ)*(u-v)^2 ≤ a+1
  rw [← sq_abs]
  change (n:ℝ)*d^2 ≤ a+1
  exact hh.le.trans (by nlinarith)

end NonparametricBayes.RegressionTree

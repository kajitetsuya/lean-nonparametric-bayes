/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakWindows

/-! # Verifying rapidly decaying and truncated scales
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, (6), and (9), PDF pp. 5–7. Log powers above
one imply the necessary tail estimate at every fixed smoothness.
The flat family includes all exponents at least two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def fastScale (d : ℝ) (_n i : ℕ) := exp (-(log (freq i))^d)

def flatScale (a : ℝ) (n i : ℕ) := if i < n then (n:ℝ)^(-a) else 0

def HeadFloor (s : ℕ → ℕ → ℝ) (D d : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ i < n, exp (-(D*(log n)^d)) ≤ |s n i| ∧ |s n i| ≤ 1

def TailWindow (s : ℕ → ℕ → ℝ) (β d : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ i ≥ sobWindow β d n,
    |s n i| ≤ tolerance β n i * (max (n:ℝ) (freq i))^(-(1+2*slack β))

theorem headFloor_fastScale {d : ℝ} (hd : 1 < d) : HeadFloor (fastScale d) 1 d := by
  refine .of_forall fun n i hi => ?_
  have hf := freq_ge i
  have he : freq i ≤ n := by
    simpa [freq] using (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ n from hi)
  rw [fastScale,abs_of_pos (exp_pos _),one_mul]
  exact ⟨exp_le_exp.mpr (neg_le_neg (rpow_le_rpow (log_nonneg hf)
    (log_le_log (zero_lt_one.trans_le hf) he) (by linarith))),
    exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg (log_nonneg hf) _))⟩

theorem headFloor_flatScale {a : ℝ} (ha : 0 ≤ a) : HeadFloor (flatScale a) a 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro i hi
  have hp : 0 < (n:ℝ) := by positivity
  rw [flatScale,ite_eq_left hi,abs_of_pos (by positivity),rpow_one]
  refine ⟨?_,rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast show 1 ≤ n from hn)
    (neg_nonpos.mpr ha)⟩
  rw [rpow_def_of_pos hp,exp_le_exp];exact le_of_eq (by ring)

theorem eventually_fast_polynomial_le {d : ℝ} (hd : 1 < d) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, exp (-(log x)^d) ≤ x^(-a) := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < d-1)).comp tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop a),eventually_gt_atTop (1:ℝ)] with x ha hx
  have hl := log_pos hx
  have he : a ≤ log x^(d-1) := ha
  rw [rpow_def_of_pos (by linarith : 0 < x) (-a),exp_le_exp,
    show log x^d = log x^(d-1)*log x by rw [← rpow_add_one hl.ne',sub_add_cancel]]
  linarith [mul_le_mul_of_nonneg_right he hl.le]

theorem tailWindow_fastScale {β d p : ℝ} (hb : 0 < β) (hd : 1 < d) (hp : 1 ≤ p) :
    TailWindow (fastScale d) β (d*p) := by
  let B := 2*(2*β+1)
  let a := (1/2+β)+B*(1+2*slack β)
  have ht : 0 < d*p := mul_pos (by linarith) (by linarith)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_fast_polynomial_le hd a)
  filter_upwards [(tendsto_logDimension hb ht).eventually (eventually_ge_atTop K),
    logDimension_bounds hb ht] with n hn he
  intro i hi
  have hx : logDimension β (d*p) n ≤ freq i := (Nat.le_ceil _).trans
    ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))
  have hy : 1 ≤ freq i := freq_ge _
  have hz : 0 < freq i := zero_lt_one.trans_le hy
  have hs : 1 ≤ B := by unfold B;linarith
  have hm : max (n:ℝ) (freq i) ≤ freq i^B := by
    refine max_le (he.2.2.trans (rpow_le_rpow (zero_le_one.trans he.1) hx
      (zero_le_one.trans hs))) ?_
    simpa using rpow_le_rpow_of_exponent_le hy hs
  rw [fastScale,abs_of_pos (exp_pos _)]
  refine (hK _ (hn.trans hx)).trans ?_
  have hv : 0 < max (n:ℝ) (freq i) := hz.trans_le (le_max_right _ _)
  have hd' := slack_pos hb
  have hm' := rpow_le_rpow_of_nonpos hv hm (by linarith : -(1+2*slack β) ≤ 0)
  refine le_trans ?_ (mul_le_mul (le_max_right _ _) hm' (by positivity)
    (tolerance_pos β n i).le)
  rw [powerScale,← rpow_mul hz.le,← rpow_add hz]
  unfold a
  exact le_of_eq (by congr 1;ring)

theorem tailWindow_flatScale {β d a : ℝ} (hb : 0 < β) (ha : 2 ≤ a) :
    TailWindow (flatScale a) β d := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro i _
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hn
  have hu : 0 < (n:ℝ) := by positivity
  have ht := tolerance_pos β n i
  rw [flatScale]
  split
  · next hi =>
    have he : freq i ≤ n := by
      simpa [freq] using (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ n from hi)
    rw [abs_of_pos (by positivity),max_eq_left he]
    have hv : flatWidth β n ≤ tolerance β n i := by
      rw [tolerance,ite_eq_left hi];exact le_max_left _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
    rw [flatWidth,← rpow_add hu]
    exact rpow_le_rpow_of_exponent_le hp (by linarith [slack_pos hb])
  rw [abs_zero]
  positivity

end NonparametricBayes.HeavyTailedSeries

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CoverageScale

/-! # Unobserved basis elements well before the truncation point
Rosa, arXiv:2512.20503v1, Theorem 3. With probability tending to one, a whole feature
has disappeared within the first ninety-nine percent of the fitted
prefix. The probability estimate uses the exact fixed design law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram
open scoped Topology
attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample

def slot {t : ℕ} (i : Fin t) := 98*t+i.val

def blocked (n : ℕ) :=
  (⋃ i : Fin (level n), avoid n (cell (slot i)))ᶜ

theorem measureReal_design_le {t : ℕ} (i : Fin t) :
    design.real (cell (slot i)) ≤ 1/(9600*(t:ℝ)^2+1) := by
  rw [measureReal_design_eq]
  apply one_div_le_one_div_of_le (by positivity)
  unfold scale slot
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) i.val,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) i.val)]

theorem eventually_measureReal_sample_le_exp : ∀ᶠ n in atTop,
    (sample design n).real (blocked n) ≤ exp (-(log (level n)/50)) := by
  filter_upwards [feasible] with n he
  let t := level n
  have hp : 0 < (t:ℝ) := he.1
  have ht : 0 < t := by exact_mod_cast hp
  have hd (i j : Fin t) (h : i ≠ j) : Disjoint (cell (slot i)) (cell (slot j)) := by
    apply cell_disjoint
    exact fun e => h (Fin.ext (Nat.add_left_cancel e))
  have h := measureReal_sample_le_exp (I := Fin t) (A := fun i => cell (slot i))
    (fun _ => measurableSet_Ioc) hd (by positivity : 0 < 9600*(t:ℝ)^2) measureReal_design_le
    (by simpa using ht) n
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [div_le_iff₀ hp]
  conv_rhs => rhs;rw [← exp_log hp]
  rw [← exp_add,exp_le_exp]
  have hl : 0 ≤ log t := log_nonneg (by exact_mod_cast ht : 1 ≤ (t:ℝ))
  apply (div_le_iff₀ (by positivity)).mpr
  have hh : (n:ℝ) ≤ 9300*(t:ℝ)^2*log t := he.2.2
  change (n:ℝ) ≤ (-(log t/50)+log t)*(9600*(t:ℝ)^2)
  linarith [mul_nonneg (sq_nonneg (t:ℝ)) hl]

theorem tendsto_measure_sample_blocked :
    Tendsto (fun n => sample design n (blocked n)) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_level)
  have hh := ENNReal.tendsto_ofReal
    (tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_div_const (by norm_num : (0:ℝ) < 50)))
  rw [ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_measureReal_sample_le_exp] with n hn
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hn)

end NonparametricBayes.UnseenBasis

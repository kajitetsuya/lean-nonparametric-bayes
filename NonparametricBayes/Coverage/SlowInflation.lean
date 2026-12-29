/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.InflationOrder
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # When the sufficient inflation is slowly varying
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. The floor-dilation limit holds for caps with vanishing additive increments. A smooth dominating cap always gives a separate slowly varying choice.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology

def stableCap (A : ℕ → ℝ) :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => A ⌊t*n⌋₊-A n) atTop (𝓝 0)

/-- The search cap `C * √(log n)`. -/
def smoothCap (C : ℝ) (n : ℕ) := C*√(log (n:ℝ))

theorem tendsto_sqrt_log_change {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => √(log (⌊t*n⌋₊:ℝ))-√(log (n:ℝ))) atTop (𝓝 0) := by
  have hx := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := ((tendsto_nat_floor_mul_div_atTop ht.le).comp hx).log ht.ne'
  have hy : Tendsto (fun n : ℕ => (⌊t*n⌋₊:ℝ)) atTop atTop :=
    hx.comp (tendsto_nat_floor_atTop.comp (hx.const_mul_atTop ht))
  have hs : Tendsto (fun n : ℕ => √(log (⌊t*n⌋₊:ℝ))+√(log (n:ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (sqrt_nonneg _))
      (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hx))
  refine (hu.div_atTop hs).congr' ?_
  filter_upwards [hy.eventually (eventually_gt_atTop 1),hx.eventually (eventually_gt_atTop 1)]
    with n hn hn'
  change 1 < (n:ℝ) at hn'
  have hl := log_pos hn
  have hr := log_pos hn'
  simp only [Function.comp_apply,log_div (zero_lt_one.trans hn).ne' (zero_lt_one.trans hn').ne']
  rw [div_eq_iff (by positivity),mul_comm (_ - _),← sq_sub_sq,sq_sqrt hl.le,sq_sqrt hr.le]

theorem stableCap_smoothCap (C : ℝ) : stableCap (smoothCap C) := by
  intro t ht
  simp_rw [smoothCap,← mul_sub]
  simpa using (tendsto_sqrt_log_change ht).const_mul C

variable {B p ρ L C u : ℝ} {A : ℕ → ℝ} {k : Seq}

theorem tendsto_inflation_div_inflation (hr : 2 ≤ ρ) (hb : 1 ≤ B) (hl : 0 ≤ L)
    (p : ℝ) (h : stableCap A) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => inflation p B ρ L (A ⌊t*n⌋₊) / inflation p B ρ L (A n))
      atTop (𝓝 1) := by
  have hp := sufficient_pos hr hl hb p 0
  have hρ : 0 < 2*ρ := by linarith
  have he := ((h t ht).const_mul (log (2*ρ))).rexp
  rw [mul_zero,exp_zero] at he
  refine he.congr fun n => ?_
  rw [inflation,inflation,mul_div_mul_left _ _ hp.ne',← rpow_sub hρ,rpow_def_of_pos hρ]

theorem polishedTail_coverage_slowInflation (h : mild k p B) (hr : 2 ≤ ρ) (hl : 0 ≤ L) (hp : u ∈ Ioo (0:ℝ) 1)
    (hc : 0 < C) (ha : allowed atTop Nat.cast A C) (M : ℕ) :
    Tendsto (fun j : ℕ => missRisk k ρ L M j (A j) u (inflation p B ρ L (smoothCap C j)))
      atTop (𝓝 0) := by
  refine tendsto_missRisk h hr hl hp hc tendsto_natCast_atTop_atTop ha ?_ M
  filter_upwards [ha] with j hj
  refine (inflation_ge hr h.2.1 hj.1 hl p).trans ?_
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) hj.2)
    (sufficient_pos hr hl h.2.1 _ _).le

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CompensatedScore
public import NonparametricBayes.Coverage.GapGeometry

/-! # Controlling the selected effective dimension by one energy inequality
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. Only the loss of the signal at the upper endpoint is needed. The maximizing index can be at either endpoint.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {a A n : ℝ} {z t : Seq} {J : ℕ}

theorem load_le (hn : 1 ≤ n) (ha : a ∈ Icc (0:ℝ) A)
    (hl : 4 ≤ log (effective A 0 n))
    (hh : 6/5*effective A 0 n ≤ effective a 0 n) :
    11/10*loadDim n A ≤ loadDim n a := by
  let x := effective A 0 n
  let y := effective a 0 n
  have hx : 0 < x := zero_lt_one.trans_le (dimension_range_bounds (ha.1.trans ha.2) le_rfl hn).1
  have hy : 0 < y := zero_lt_one.trans_le (dimension_range_bounds ha.1 le_rfl hn).1
  have he : log y * degree a 0 = log x * degree A 0 :=
    (log_effective_eq_log (zero_lt_one.trans_le hn) ha.1 le_rfl).trans
      (log_effective_eq_log (zero_lt_one.trans_le hn) (ha.1.trans ha.2) le_rfl).symm
  have hp : 0 < log y := lt_of_lt_of_le
    (show 0 < log x by change 4 ≤ log x at hl;linarith)
    (log_le_log hx (dimension_anti ha.1 le_rfl hn ha.2))
  have hu := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hu
  have hv := mul_le_mul_of_nonneg_right hu hx.le
  simp only [sub_mul,div_mul_cancel₀ _ hx.ne'] at hv
  change 6/5*x ≤ y at hh
  change 4 ≤ log x at hl
  have hf : 11/10*x*log y ≤ y*log x := by
    linarith only [hv,hh,hx,mul_le_mul_of_nonneg_left hl (show 0 ≤ y-11/10*x by linarith)]
  have hd := zero_lt_one.trans_le (one_le_degree (ha.1.trans ha.2) (le_refl (0:ℝ)))
  change 11/10*(degree A 0*x) ≤ degree a 0*y
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right hf hd.le,congrArg (fun c => y*c) he]

theorem dimension_penalty_lt (hn : 1 ≤ n) (ht : ∀ i ≥ J, t i = 0)
    (hz : z ∈ goodScore direct t n 0 1 A)
    (he : 4 ≤ effective A 0 n) (hl : 4 ≤ log (effective A 0 n))
    (hc : maximizes direct n A (readings direct t n z) a)
    (hu : n*penalty t n J A ≤ tolerance 1/40 * loadDim n A) :
    effective a 0 n < 6/5*effective A 0 n := by
  by_contra! h
  have hh := load_le hn hc.1 hl h
  have hx := (compensated_strictMonoOn hn ht hz he).monotoneOn hc.1
    (show A ∈ Icc (0:ℝ) A from ⟨hc.1.1.trans hc.1.2,le_rfl⟩) hc.1.2
  have hy := hc.2 A ⟨hc.1.1.trans hc.1.2,le_rfl⟩
  have ht' := mul_nonneg (zero_le_one.trans hn)
    (penalty_nonneg t (zero_lt_one.trans_le hn) J a)
  have hp : 0 < loadDim n A := mul_pos
    (zero_lt_one.trans_le (one_le_degree (hc.1.1.trans hc.1.2) le_rfl)) (by linarith)
  unfold compensated at hx
  unfold tolerance at hu hx
  linarith

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WaveLowHigh

/-! # From coefficient recovery to uniform loss
Agapiou and Castillo, arXiv:2308.04916v3, Theorem 3, PDF p. 10 and (B.3), p. 29. Each coefficient
sequence in the good box defines an absolutely summable expansion
at every point. The bound is independent of the evaluation point.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {X : Type*} {ψ : Wave → X → ℝ} {f g : Wave → ℝ}
    {x t R C L β M : ℝ}

def waveConstant (β : ℝ) := ∑' r : ℕ, dyad r^(-(β/2))

theorem row_sub (ψ : Wave → X → ℝ) (f g : Wave → ℝ) (z : X) (l : ℕ) :
    row ψ (f-g) z l = row ψ f z l - row ψ g z l := by
  simp [row,sub_mul,Finset.sum_sub_distrib]

theorem summable_row_and_tsum_abs_row_le_sqrt (hψ : Localized ψ C) (hx : 1 ≤ x) (ht : 0 < t)
    (hr : 0 ≤ R)
    (hb : 0 < β) (hl : 1 ≤ L) (hm : M ≤ L^3) (hg : RegularWave g β M)
    (hf : f ∈ waveBox g (firstAbove x) t R (fun i => cap β L x (waveFreq i))) (z : X) :
    Summable (row ψ f z) ∧ (∑' l, |row ψ (f-g) z l|) ≤
      R/t*C*(6*√x) + (2*C*L^3*x^(-β))*waveConstant β := by
  have h := abs_row_le hψ (zero_lt_one.trans_le hx) hb hl hm hg hf z
  let j := firstAbove x
  let F := row ψ (f-g) z
  have hd := (dyad_summable (by positivity : 0 < β/2)).mul_left (2*C*L^3*x^(-β))
  have hs : Summable (fun r => F (r+j)) := hd.of_norm_bounded fun r =>
    (Real.norm_eq_abs _).trans_le (h r)
  have he : Summable F := (summable_nat_add_iff j).mp hs
  have hg' := hψ.summable_row hb hg z
  have hf' : Summable (row ψ f z) := by
    refine (he.add hg').congr fun l => ?_
    simp [F,row_sub]
  refine ⟨hf',?_⟩
  have hh : Summable (fun l => |F l|) := he.abs
  change (∑' l, |F l|) ≤ _
  rw [← hh.sum_add_tsum_nat_add j]
  refine add_le_add (low_rows_le hψ hx ht hr hf z) ?_
  exact (hs.abs.tsum_le_tsum h hd).trans_eq tsum_mul_left

def waveSlack (β C : ℝ) := 6*C + 2*C*waveConstant β

theorem headRadius_le_log {n p : ℝ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hp : 1 ≤ p) (hb : 0 < β) (hc : 0 ≤ C)
    (hu : waveSlack β C ≤ log n) :
    let x := effective β 0 n
    headRadius p (log n)/√n*C*(6*√x) +
      (2*C*(log n)^3*x^(-β))*waveConstant β ≤
      (log n)^(p+3)*baseRate β 0 n := by
  intro x
  have hx : 0 < x := by unfold x effective;positivity
  have hL : 0 < log n := by linarith
  have he : √x = √n * baseRate β 0 n := by
    simpa using sqrt_effective_eq_sqrt hb (le_refl 0) hn
  have hr : 0 < baseRate β 0 n := by unfold baseRate;positivity
  have hw : 0 ≤ waveConstant β := by
    exact tsum_nonneg fun r => rpow_nonneg (zero_le_one.trans (dyad_ge r)) _
  have ha : headRadius p (log n) ≤ log n ^ (p+2) := by
    rw [headRadius,← rpow_add_one hL.ne']
    exact rpow_le_rpow_of_exponent_le hl (by linarith)
  have hd : (log n)^3 ≤ log n ^ (p+2) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hl (by push_cast;linarith)
  have hs : headRadius p (log n)/√n*C*(6*√x) =
      6*C*headRadius p (log n)*baseRate β 0 n := by
    rw [he]; field_simp
  rw [hs,← show baseRate β 0 n = x^(-β) from base_eq hn _ _,show p+3 = p+2+1 by ring,
    rpow_add_one hL.ne']
  have h₁ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 6*C*baseRate β 0 n)
  have h₂ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*C*baseRate β 0 n*waveConstant β)
  have h₃ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ log n ^ (p+2)*baseRate β 0 n)
  unfold waveSlack at h₃
  linarith

end NonparametricBayes.HeavyTailedSeries

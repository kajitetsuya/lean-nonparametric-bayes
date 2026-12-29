/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavyIntervals
public import NonparametricBayes.Series.NoiseSchedule

/-! # Paying for all low frequency witnesses
Agapiou and Castillo, arXiv:2308.04916v3, Conditions (5)–(8), PDF p. 4, Theorems 1–3, pp. 7–10.
Any scales above a log-square floor and with polynomially bounded
predicted width suffice. A single power works uniformly over the cut.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

def headRadius (p L : ℝ) := L^p * L

def headConstant (C p D : ℝ) := 9+C*(1+D^p)

theorem two_mul_le_headRadius_and_sq_le {L C p D a : ℝ} (hl : 4 ≤ L) (hc : 0 ≤ C) (hp : 1 ≤ p)
    (hd : 0 ≤ D) (ha : 0 ≤ a) (hu : a ≤ 2*L) (hb : 8*headConstant C p D ≤ L^2) :
    2*a ≤ headRadius p L ∧
    (a+1)^2/2 + (logPrice C p (exp (D*L^2)-1)+L)+2*L ≤ headRadius p L ^ 2 / 8 := by
  have hl' : 1 ≤ L := by linarith
  have hp' : L ≤ L^p := by simpa using rpow_le_rpow_of_exponent_le hl' hp
  constructor
  · unfold headRadius
    nlinarith
  have he : (L^2)^p = (L^p)^2 := by
    have h : 0 ≤ L := by linarith
    rw [← rpow_natCast_mul h,← rpow_mul_natCast h,mul_comm]
  have hq : L^2 ≤ (L^p)^2 := pow_le_pow_left₀ (by linarith) hp' _
  have hz : 1 ≤ (L^p)^2 := by nlinarith
  rw [logPrice,show 1+(exp (D*L^2)-1) = exp (D*L^2) by ring,log_exp,mul_rpow hd (sq_nonneg _),he,headRadius,mul_pow]
  have h₁ : (a+1)^2/2+3*L ≤ 9*(L^p)^2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ a+1) (by linarith : a+1 ≤ 3*L) 2]
  have h₂ := mul_le_mul_of_nonneg_left hz hc
  unfold headConstant at hb
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (L^p))]

theorem center_budget_le {L D G g s : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ D)
    (hg : |g| ≤ G) (hs : exp (-(D*L^2)) ≤ |s|) (hb : G+2 ≤ exp (L^2)) :
    |g/s| + exp (-L) ≤ exp ((D+1)*L^2)-1 := by
  have hv := (exp_pos _).trans_le hs
  have hh : |g/s| ≤ G * exp (D*L^2) := by
    rw [abs_div,div_le_iff₀ hv]
    refine hg.trans ?_
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg ((abs_nonneg _).trans hg) (exp_pos (D*L^2)).le)
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at h
    exact h
  rw [add_mul,one_mul,exp_add]
  have hn : 1 ≤ exp (D*L^2) := one_le_exp_iff.mpr (by positivity)
  have he : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hb (exp_pos (D*L^2)).le]

theorem resolves_low {H : Measure ℝ} {C p D G : ℝ} (hf : IntervalFloor H C p)
    (hc : 0 ≤ C) (hp : 1 ≤ p) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ k t s g : ℝ, 1 ≤ k → k ≤ n → |g| ≤ G →
      exp (-(D*(log n)^2)) ≤ |s| → |t*s| ≤ n →
      Resolves H t s g (noiseLevel n k) (headRadius p (log n)) (2*log n) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp ht
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 4),
    ht'.eventually (eventually_ge_atTop (8*headConstant C p (D+1))),
    ht'.eventually (eventually_ge_atTop (G+2))] with n hn hl hb hg'
  intro k t s g hk hu hg hs hm
  simp only [Function.comp_apply] at hb hg'
  have hp' := (noiseLevel_le hl hk).1
  have hq : G+2 ≤ exp ((log n)^2) :=
    le_trans hg' (by linarith [add_one_le_exp ((log n)^2)])
  obtain ⟨hr,hz⟩ :=
      two_mul_le_headRadius_and_sq_le hl hc hp (by linarith : 0 ≤ D+1) (zero_le_one.trans hp')
    (low_noise_le (by linarith : 0 < k) hu) hb
  refine hf.resolves (abs_pos.mp ((exp_pos _).trans_le hs))
    (center_budget_le (by linarith) hd hg hs hq) ?_ hr hz
  rw [exp_neg,exp_log (by positivity : 0 < (n:ℝ)),← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hm

end NonparametricBayes.HeavyTailedSeries

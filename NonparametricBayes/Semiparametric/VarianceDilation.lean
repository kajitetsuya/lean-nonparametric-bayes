/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.GainDilation

/-! # A direct bound on effective variance increments
GV (2017), Theorem 12.17(iv), pp. 386–387. No regular variation is needed for this bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {c : ℕ → ℝ} {v : ℕ → ℝ≥0} {n m : ℕ}

def effective (c : ℕ → ℝ) (v : ℕ → ℝ≥0) (n : ℕ) := (postVar c v (noise n):ℝ)

theorem functional_positive (hv : ∀ i, 0 < v i) (hc : compatible c v)
    (h : c ≠ 0) (hn : 0 < n) :
    0 < sampleVar c v (noise n) ∧ 0 < postVar c v (noise n) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ha : 0 < gain (v i) (noise n) := by
    rw [gain_eq_response _ hn]
    exact response_positive (hv i) (by positivity)
  have hb : 0 < c i^2 := sq_pos_of_ne_zero hi
  change 0 < (sampleVar c v (noise n):ℝ) ∧ 0 < (postVar c v (noise n):ℝ)
  rw [sampleVar_eq,postVar_eq]
  exact ⟨(sample_summable hc (noise_ne hn)).tsum_pos (fun j => by positivity)
    i (by positivity),(post_summable hc (noise_ne hn)).tsum_pos
      (fun j => mul_nonneg (sq_nonneg _) (gain_mem_Icc_zero _ _).1) i (mul_pos hb ha)⟩

theorem abs_tsum_le {x y z : ℕ → ℝ} {K : ℝ}
    (hx : Summable x) (hy : Summable y) (hz : Summable z)
    (h : ∀ i, |y i-x i| ≤ K*(x i-z i)) :
    |(∑' i, y i)-(∑' i, x i)| ≤ K*((∑' i, x i)-(∑' i, z i)) := by
  rw [← hy.tsum_sub hx,← hx.tsum_sub hz,← tsum_mul_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (hy.sub hx).norm).trans
    ((hy.sub hx).norm.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs];exact h i)
      ((hx.sub hz).mul_left K))

theorem abs_effective_le_effective (hc : compatible c v) (hn : 0 < n) (hm : 0 < m)
    {K : ℝ} (hk : 1 ≤ K) (hnm : (n:ℝ) ≤ K*m) (hmn : (m:ℝ) ≤ K*n) :
    |effective c v m-effective c v n| ≤
      K*(effective c v n-(sampleVar c v (noise n):ℝ)) := by
  have hx := post_summable hc (noise_ne hn)
  have hy := post_summable hc (noise_ne hm)
  have hz := sample_summable hc (noise_ne hn)
  unfold effective
  rw [postVar_eq,postVar_eq,sampleVar_eq]
  refine abs_tsum_le hx hy hz (fun i => ?_)
  have hu := abs_response_le_response (v i).coe_nonneg (show 0 < (n:ℝ) by positivity)
    (show 0 < (m:ℝ) by positivity) hk hnm hmn
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    gain_eq_response _ hn,gain_eq_response _ hm]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg (c i))).trans_eq (by ring)

theorem tendsto_sampleVar_div_effective (hv : ∀ i, 0 < v i) (hc : compatible c v)
    (h : c ≠ 0) {t : ℕ → ℝ} (ht : Tendsto (fun n => gap c v (noise n) t) atTop (𝓝 0)) :
    Tendsto (fun n => (sampleVar c v (noise n):ℝ)/effective c v n) atTop (𝓝 1) :=
  (gaussian_necessary ((eventually_gt_atTop 0).mono fun _ hn =>
    functional_positive hv hc h hn) ht).1

end NonparametricBayes.WhiteNoise

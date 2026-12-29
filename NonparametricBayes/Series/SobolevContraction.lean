/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.PosteriorProjection

/-! # Conjugate Gaussian sequence contraction at the Sobolev rate
GV (2017), (9.18) and Theorem 9.21, pp. 257–259. Coordinates
start at zero, hence the frequency i+1. The active variances
need only satisfy the lower half of the source comparison.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- The cutoff `⌊n ^ (1 / (2 * α + 1))⌋`. -/
def sobolevCut (α : ℝ) (n : ℕ) := ⌊(n:ℝ)^(1/(2*α+1):ℝ)⌋₊

/-- The Sobolev rate `n ^ (-α / (2 * α + 1))`. -/
def sobolevRate (α : ℝ) (n : ℕ) := (n:ℝ)^(-α/(2*α+1):ℝ)

/-- The Sobolev weight `(i + 1) ^ (2 * α)`. -/
def frequencyWeight (α : ℝ) (i : ℕ) := ((i:ℝ)+1)^(2*α)

theorem sobolev_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    sobolevCut α n * (n:ℝ)⁻¹ ≤ (sobolevRate α n)^2 ∧
    ∀ i ≥ sobolevCut α n, 1 ≤ (sobolevRate α n)^2 * frequencyWeight α i := by
  let N := (n:ℝ)^(1/(2*α+1):ℝ)
  have hp : 0 < (n:ℝ) := by positivity
  have h : 0 < 2*α+1 := by positivity
  have he : (sobolevRate α n)^2 = N⁻¹ ^ (2*α) := by
    unfold sobolevRate N
    rw [← Real.rpow_mul_natCast hp.le,Real.inv_rpow (by positivity),
      ← Real.rpow_mul hp.le,← Real.rpow_neg hp.le]
    congr 1
    push_cast
    ring
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ N)) (inv_pos.mpr hp).le) ?_
    unfold sobolevRate
    rw [← Real.rpow_mul_natCast hp.le,← div_eq_mul_inv,div_le_iff₀ hp]
    conv_rhs => rhs;rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hp]
    exact le_of_eq (by congr 1;push_cast;field_simp;ring)
  intro i hi
  have hi' : N ≤ (i:ℝ)+1 :=
    (Nat.lt_floor_add_one N).le.trans (by gcongr;exact_mod_cast hi)
  have hN : 0 < N := by unfold N;positivity
  rw [he,frequencyWeight,Real.inv_rpow hN.le,← div_eq_inv_mul,
    le_div_iff₀ (by positivity),one_mul]
  exact Real.rpow_le_rpow hN.le hi' (by positivity)

theorem contracts_gaussian_sequence {α D : ℝ} (hα : 0 < α) (hD : 1 ≤ D)
    (m t : ℕ → ℝ) (w : ℕ → ℕ → ℝ≥0)
    (he : Summable (fun i => frequencyWeight α i * (m i-t i)^2))
    (ha : ∀ᶠ n in atTop, ∀ i < sobolevCut α n,
      1 ≤ D * sobolevCut α n * (w n i:ℝ) * frequencyWeight α i)
    (ho : ∀ᶠ n in atTop, ∀ i ≥ sobolevCut α n, w n i = 0)
    (R : ℕ → Kernel (ℕ → ℝ) (ℕ → ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ᶠ n in atTop, IsPosterior (sequenceLaw m (w n))
      (sequenceExperiment (fun _ => (n:ℝ≥0)⁻¹)) (R n)) :
    Contracts atTop (fun n : ℕ => sequenceLaw t (fun _ => (n:ℝ≥0)⁻¹)) R
      (fun _ => sequenceDistance t) (fun n => ENNReal.ofReal (sobolevRate α n)) := by
  let E := ∑' i, frequencyWeight α i * (m i-t i)^2
  have hb (i) : 1 ≤ frequencyWeight α i :=
    Real.one_le_rpow (by simp) (by positivity)
  have hn (i) : 0 ≤ frequencyWeight α i * (m i-t i)^2 :=
    mul_nonneg (zero_le_one.trans (hb i)) (sq_nonneg _)
  have hE : 0 ≤ E := tsum_nonneg hn
  refine contracts_of_mean_power (k := 2) (C := D*E+2) (by decide)
    (fun _ => measurable_sequenceDistance t) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn'
    exact ⟨ENNReal.ofReal_pos.mpr (by unfold sobolevRate;positivity),ENNReal.ofReal_lt_top⟩
  filter_upwards [ha,ho,hR,eventually_gt_atTop 0] with n ha' ho' hR' hn'
  obtain ⟨hs,ht⟩ := sobolev_bounds hα hn'
  have hr : 0 < sobolevRate α n := by unfold sobolevRate; positivity
  simp_rw [sequenceDistance_sq,← ENNReal.ofReal_pow hr.le]
  refine posterior_projection_risk_le (Finset.range (sobolevCut α n)) (by positivity) hE hD hb ?_ ?_
      ?_ ?_ hR'
  · exact (ENNReal.ofReal_tsum_of_nonneg hn he).symm.le
  · simpa using hs
  · simpa only [Finset.mem_range,Finset.card_range] using ha'
  · intro i hi
    have hgi : sobolevCut α n ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
    exact ⟨ho' i hgi, ht i hgi⟩

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalComparison

/-! # Variance matching on the full square-summable class
GV (2017), Theorem 12.17, p. 386. The zero functional is handled without forming a variance quotient.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {K : Type*} {l : Filter K} {c t : ℕ → ℝ} {v : ℕ → ℝ≥0} {s : K → ℝ}

theorem tendsto_dominated_diagonal {b : K → ℕ → ℝ} (hc : Summable fun i => c i^2)
    (hb : ∀ k i, b k i ∈ Icc (0:ℝ) 1)
    (ht : ∀ i, Tendsto (fun k => b k i) l (𝓝 1)) :
    Tendsto (fun k => ∑' i, c i^2*b k i) l (𝓝 (∑' i, c i^2)) := by
  refine tendsto_tsum_of_dominated_convergence hc ?_ (.of_forall fun k i => ?_)
  · intro i
    simpa only [mul_one] using (ht i).const_mul (c i^2)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hb k i).1)]
  exact mul_le_of_le_one_right (sq_nonneg _) (hb k i).2

theorem tendsto_postVar (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun k => (postVar c v (s k):ℝ)) l (𝓝 (∑' i, c i^2)) := by
  simp_rw [postVar_eq]
  exact tendsto_dominated_diagonal hc (fun _ _ => gain_mem_Icc_zero _ _)
      (fun i => tendsto_gain (hv i) hs)

theorem tendsto_sampleVar (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun k => (sampleVar c v (s k):ℝ)) l (𝓝 (∑' i, c i^2)) := by
  simp_rw [sampleVar_eq]
  refine tendsto_dominated_diagonal hc (fun n i => ⟨sq_nonneg _,?_⟩) ?_
  · obtain ⟨h₀,h₁⟩ := gain_mem_Icc_zero (v i) (s n)
    nlinarith
  intro i
  simpa only [one_pow] using (tendsto_gain (hv i) hs).pow 2

theorem gap_zero (v : ℕ → ℝ≥0) (σ : ℝ) (t : ℕ → ℝ) :
    gap 0 v σ t = 0 := by
  have hb : bias 0 v σ t = 0 := by
    rw [bias_eq]
    exact sumsTo.ordered_eq (by unfold sumsTo prefixSum;simp)
  simp [gap,hb,sampleVar,postVar,spread]

theorem tendsto_gap (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (hs : Tendsto s l (𝓝 0)) (hb : Tendsto (fun k => bias c v (s k) t) l (𝓝 0)) :
    Tendsto (fun k => gap c v (s k) t) l (𝓝 0) := by
  by_cases h : c = 0
  · simp only [h,gap_zero]
    exact tendsto_const_nhds
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hp : 0 < ∑' i, c i^2 := hc.tsum_pos (fun _ => sq_nonneg _) i (sq_pos_of_ne_zero hi)
  unfold gap
  exact tendsto_tvDist_gaussianReal hp (tendsto_sampleVar hv hc hs) (tendsto_postVar hv hc hs)
      (by simpa using hb)

end NonparametricBayes.WhiteNoise

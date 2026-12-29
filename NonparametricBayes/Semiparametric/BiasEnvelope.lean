/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalLimitL2

/-! # A scale-free condition for fixed truths
GV (2017), Theorem 12.17(i), pp. 386–387. Absolute summability after scaling the truth by the prior standard deviations suffices for the scaled bias. The truth series itself may converge conditionally.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def controlled (c t : ℕ → ℝ) (v : ℕ → ℝ≥0) :=
  Summable fun i => |c i*t i| / √(v i:ℝ)

variable {K : Type*} {l : Filter K} {s : K → ℝ} {c t : ℕ → ℝ} {v : ℕ → ℝ≥0}

theorem norm_drift_le {u : ℝ≥0} (hu : 0 < u) (b x σ : ℝ) :
    ‖b * drift u x σ‖ ≤ |b*x| / √(u:ℝ) := by
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,div_pow,sq_abs,mul_pow,sq_sqrt u.coe_nonneg, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((sq_drift_le_sq_div hu x σ).trans ?_) (sq_nonneg _)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [u.coe_nonneg])

theorem controlled_summable (hv : ∀ i, 0 < v i) (h : controlled c t v) (σ : ℝ) :
    Summable fun i => c i*drift (v i) (t i) σ :=
  Summable.of_norm_bounded h (fun i => norm_drift_le (hv i) (c i) (t i) σ)

theorem bias_eq_tsum_drift (hv : ∀ i, 0 < v i) (h : controlled c t v) (σ : ℝ) :
    bias c v σ t = ∑' i, c i*drift (v i) (t i) σ :=
  (bias_eq _ _ _ _).trans (sumsTo_tsum (controlled_summable hv h σ)).ordered_eq

theorem controlled_admissible (hv : ∀ i, 0 < v i) (ht : definedAt c t) (h : controlled c t v)
    (σ : ℝ) : admissible c v σ t := by
  refine ⟨ht,?_⟩
  rw [bias_eq_tsum_drift hv h]
  exact sumsTo_tsum (controlled_summable hv h σ)

theorem tendsto_bias (hv : ∀ i, 0 < v i) (h : controlled c t v) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun k => bias c v (s k) t) l (𝓝 0) := by
  simp_rw [bias_eq_tsum_drift hv h]
  have he (i : ℕ) : Tendsto (fun k => c i*drift (v i) (t i) (s k)) l (𝓝 0) := by
    simpa using (tendsto_drift (hv i) (t i) hs).const_mul (c i)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence h he
    (.of_forall fun _ i => norm_drift_le (hv i) _ _ _)

theorem tendsto_controlled_gap (hv : ∀ i, 0 < v i) (hc : Summable fun i => c i^2)
    (h : controlled c t v) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun k => gap c v (s k) t) l (𝓝 0) :=
  tendsto_gap hv hc hs (tendsto_bias hv h hs)

end NonparametricBayes.WhiteNoise

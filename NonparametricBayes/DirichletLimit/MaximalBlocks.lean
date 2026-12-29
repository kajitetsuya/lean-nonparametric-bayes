/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.IteratedLogScale

/-! # From a maximal quantile inequality to almost sure iterated-logarithm control
GV (2017), Theorem 12.5, pp. 366–367, Only one-sided threshold indicators indexed by rationals are used in the maximal input.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology

/-- The indicator of the half-line `[q, ∞)`. -/
def upward (q : ℚ) := (Ici (q:ℝ)).indicator fun _ => (1:ℝ)

/-- The sum of `f` over the first `k` observations, centered by `k` times its mean under `P`. -/
def centeredCount (P : Measure ℝ) (z : ℕ → ℝ) (k : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range k, (f (z i) - ∫ t, f t ∂P)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Measure ℝ}
    {Z : Ω → ℕ → ℝ} {C : ℝ}

/-- Eventually in `N`, the centered counts at rational thresholds up to time `N` reach `√N * (C +
x)` in absolute value with outer probability at most `exp (-2 * x ^ 2)`, for all `x ≥ 0`. -/
def MaximalBound (μ : Measure Ω) (P : Measure ℝ) (Z : Ω → ℕ → ℝ) (C : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
    μ {ω | ∃ k ≤ N, ∃ q : ℚ, √N*(C+x) ≤ |centeredCount P (Z ω) k (upward q)|} ≤
      ENNReal.ofReal (exp (-2*x^2))

def blockException (P : Measure ℝ) (Z : Ω → ℕ → ℝ) (C : ℝ) (d : ℕ) :=
  {ω | ∃ k ≤ 2^d, ∃ q : ℚ,
    √((2^d:ℕ):ℝ)*(C+√(log d)) ≤ |centeredCount P (Z ω) k (upward q)|}

theorem MaximalBound.ae_eventually_notMem_blockException (h : MaximalBound μ P Z C) :
    ∀ᵐ ω ∂μ, ∀ᶠ d in atTop, ω ∉ blockException P Z C d := by
  apply ae_eventually_notMem_of_rare_outside (C := 1)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))).eventually h,
    eventually_ge_atTop 1] with d hd hn
  have hs := hd (√(log d)) (sqrt_nonneg _)
  rw [sq_sqrt (log_nonneg (by exact_mod_cast hn)),exp_log_neg_two hn] at hs
  rw [one_mul]
  exact hs

theorem MaximalBound.ae_eventually_abs_centeredCount_le (h : MaximalBound μ P Z C) (hc : 0 ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ q : ℚ,
      |centeredCount P (Z ω) n (upward q)| ≤ n*(2*(C+2)*frequency n) := by
  filter_upwards [h.ae_eventually_notMem_blockException] with ω hω
  filter_upwards [depth_tendsto.eventually hω,eventually_depth_scale_le hc] with n hn hs
  intro q
  exact le_of_not_gt fun hx => hn ⟨n,depth_le n,q,hs.trans hx.le⟩

end NonparametricBayes.KieferCoupling

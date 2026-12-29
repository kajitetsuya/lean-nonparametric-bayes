/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.PenaltyPrior

/-! # Double exponential complexity and statistical resolution
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, equations (3.5), (4.5), Theorem 1. Both filters apply to
latent structures, even if distinct structures induce identical laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

variable {Θ : Type*} [MeasurableSpace Θ] {γ : Measure Θ} [IsProbabilityMeasure γ]
    {n : ℕ} {e D : Θ → ℝ} {u v r : ℝ} {W : Set Θ}

/-- The statistical cost `n * e θ ^ 2` plus the double exponential complexity penalty. -/
def cost (n : ℕ) (e D : Θ → ℝ) (θ : Θ) :=
  n * (e θ)^2 + exp (exp (D θ))

def sieve (n : ℕ) (e D : Θ → ℝ) (r : ℝ) :=
  {θ | e θ ≤ r ∧ D θ ≤ log (2*log n)}

theorem measurableSet_sieve (he : Measurable e) (hd : Measurable D) :
    MeasurableSet (sieve n e D r) :=
  (measurableSet_le he measurable_const).inter (measurableSet_le hd measurable_const)

omit [MeasurableSpace Θ] in
theorem le_cost (hu : 5*u ≤ n) (hr : 0 ≤ r) (hv : 5*u ≤ r^2)
    (θ : Θ) (h : θ ∈ (sieve n e D r)ᶜ) :
    5*((n:ℝ)*u) ≤ cost n e D θ := by
  unfold cost
  by_cases he : e θ ≤ r
  · have hd : log (2*log n) ≤ D θ := le_of_not_ge (fun hD => h ⟨he,hD⟩)
    have h₁ := (le_exp_log (2*log n)).trans (exp_le_exp.mpr hd)
    have h₂ : (n:ℝ)^2 ≤ exp (exp (D θ)) := by
      refine le_trans ?_ (exp_le_exp.mpr h₁)
      rw [two_mul,exp_add,sq]
      exact mul_self_le_mul_self (by positivity) (le_exp_log _)
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),
      show 0 ≤ (n:ℝ)*(e θ)^2 by positivity]
  have h₃ := pow_le_pow_left₀ hr (le_of_not_ge he) 2
  linarith [mul_le_mul_of_nonneg_left (hv.trans h₃) (Nat.cast_nonneg (α := ℝ) n),
    exp_pos (exp (D θ))]

theorem graph_price (hw : MeasurableSet W) (hm : ENNReal.ofReal (exp (-v)) ≤ γ W)
    (hc : ∀ θ ∈ W, v + cost n e D θ ≤ n*u)
    (he : Measurable e) (hd : Measurable D) (hu : 5*u ≤ n)
    (hr : 0 ≤ r) (hv : 5*u ≤ r^2) :
    ENNReal.ofReal (exp (-(n*u))) ≤ priced γ (cost n e D) W ∧
    priced γ (cost n e D) (sieve n e D r)ᶜ ≤ ENNReal.ofReal (exp (-(4*(n*u)))) := by
  have h := le_local_price (c := cost n e D) (v := n*u-v) hw hm (fun θ hθ => by
    linarith [hc θ hθ])
  rw [show v+(n*u-v) = n*u by ring] at h
  have hp := price_bounds (fun θ => by unfold cost;positivity) hw h
  exact ⟨hp.1,hp.2 _ (measurableSet_sieve he hd).compl (le_cost hu hr hv)⟩

end NonparametricBayes.DeepGaussianProcess

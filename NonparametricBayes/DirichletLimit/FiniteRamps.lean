/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ContinuousTail

/-! # Certified finite-permutation expectations for cdf tests
GV (2017), Corollary 12.4, p. 365. Identify the comparison law by its threshold
coordinates. The test is evaluated only on the actual permutation
orbit, so arbitrary ties are allowed in this deterministic step.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open SignWalk

variable {I : Type*} {c : ℝ → I} {m : ℕ}
    {Y : Equiv.Perm (Fin (2*m)) → I → ℝ} {x : Fin (2*m) → ℝ}

theorem ramps_bounds
    (hy : ∀ σ t, Y σ (c t) =
      (√(↑(2*m:ℕ):ℝ))⁻¹*rangeSum x (signed (initialSigns m) ∘ σ) t)
    (two : Bool) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    let v := (∑ σ, rampTest c two a d (Y σ)) / (Fintype.card (Equiv.Perm (Fin (2*m))):ℝ)
    d*averageHit x two (a+d) ≤ v ∧ v ≤ d*averageHit x two a := by
  intro v
  have he (σ : Equiv.Perm (Fin (2*m))) (t) : exceeds two t x (signed (initialSigns m) ∘ σ) ↔ cross c two t (Y σ) := by
    unfold exceeds cross
    simp_rw [hy]
  unfold averageHit v
  rw [← mul_div_assoc,← mul_div_assoc,Finset.mul_sum,Finset.mul_sum]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun σ _ => ?_
    split
    · rename_i h;rw [mul_one];exact le_rampTest hd ((he _ _).mp h)
    rw [mul_zero];exact (rampTest_mem_Icc_zero c two a hd.le _).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun σ _ => ?_
  split
  · rw [mul_one];exact (rampTest_mem_Icc_zero c two a hd.le _).2
  rename_i h;rw [mul_zero]
  exact rampTest_nonpos hd (mt (he _ _).mpr h)

end NonparametricBayes.BridgeLimit

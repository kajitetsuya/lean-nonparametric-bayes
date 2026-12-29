/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.LatticeTest
public import NonparametricBayes.DirichletLimit.ReflectionLimit

/-! # Distribution of the balanced sign cdf bootstrap
GV (2017), Corollary 12.4, p. 365. The permutation average is
distribution-free on every sample with no ties. No probability
assumption on the observations enters this conditional calculation.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

open BridgeLimit
open scoped Topology

/-- The limiting tail probability: the Kolmogorov tail if `two` is true, and `exp (-2 * t ^ 2)`
otherwise. -/
def tail (two : Bool) (t : ℝ) := if two then kolmogorov t else exp (-2*t^2)

/-- The proportion of permutations of the balanced signs for which the signed cdf process exceeds
`t`. -/
def averageHit {m : ℕ} (x : Fin (2*m) → ℝ) (two : Bool) (t : ℝ) :=
  (∑ σ : Equiv.Perm (Fin (2*m)),
    if exceeds two t x (signed (initialSigns m) ∘ σ) then (1:ℝ) else 0) /
    Fintype.card (Equiv.Perm (Fin (2*m)))

theorem averageHit_eq_hitRate {m : ℕ} {t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {x : Fin (2*m) → ℝ} (hx : Function.Injective x) (two : Bool) :
    averageHit x two t = hitRate (corridor two (barrier t m)) m := by
  rw [averageHit,← sum_eq_hitRate _ (initial_balanced_eq_zero m)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (Tuple.sort x)) _ _ fun σ => ?_
  refine if_congr ?_ rfl rfl
  have he := hit_iff hm ht two hx (w := initialSigns m ∘ σ)
    ((terminal_perm_eq _ _).trans (initial_balanced_eq_zero m))
  exact he

theorem tendsto_averageHit (x : ∀ m : ℕ, Fin (2*m) → ℝ)
    (hx : ∀ᶠ m in atTop, Function.Injective (x m))
    (two : Bool) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => averageHit (x m) two t) atTop (𝓝 (tail two t)) := by
  have hh : Tendsto (fun m => hitRate (corridor two (barrier t m)) m)
      atTop (𝓝 (tail two t)) := by
    cases two
    · exact tendsto_one_boundary ht
    exact tendsto_two ht
  refine hh.congr' ?_
  filter_upwards [hx,eventually_gt_atTop 0] with m hm hi
  exact (averageHit_eq_hitRate hi ht hm two).symm

end NonparametricBayes.SignWalk

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfLevels

/-! # Summation of the high frequency CDF remainder
Castillo (2017), Theorem 2, p. 2079. The bound holds at
any point where the dyadic ramp approximation converges.
It is independent of the evaluation point.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped unitInterval NNReal Topology
namespace NonparametricBayes

def levelTail (E : ℕ → ℝ) (k : ℕ) := ∑' i, E (k+1+i)

theorem tendsto_levelTail (E : ℕ → ℝ) : Tendsto (levelTail E) atTop (𝓝 0) := by
  have ht := (tendsto_sum_nat_add E).comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun k => ?_
  unfold levelTail
  exact tsum_congr fun i => by rw [add_comm i]

theorem abs_sub_levelIntegral_le_levelTail {E : ℕ → ℝ} (hs : Summable E)
    {q : List Bool → ℝ} (hq : ∀ l, q (false::l)+q (true::l) = q l)
    {x : I} {v : ℝ} (hv : Tendsto (fun j => levelIntegral q j x) atTop (𝓝 v))
    {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    (he : ∀ j > k, r*|tentLevel (haarMass q) j x| ≤ E j) :
    r*|v-levelIntegral q (k+1) x| ≤ levelTail E k := by
  have ht := (hv.comp (tendsto_add_atTop_nat (k+1))).sub_const (levelIntegral q (k+1) x)
  refine le_of_tendsto (ht.abs.const_mul r) (.of_forall fun m => ?_)
  change r*|levelIntegral q (m+(k+1)) x - levelIntegral q (k+1) x| ≤ _
  rw [add_comm m,levelIntegral_sum hq,levelIntegral_sum hq,sum_range_add,← add_assoc,
    add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans ?_
  rw [mul_sum]
  have hu : Summable (fun i => E (k+1+i)) := by
    simpa only [add_comm _ (k+1)] using (summable_nat_add_iff (k+1)).mpr hs
  refine (sum_le_sum (g := fun i => E (k+1+i)) fun i _ => he _ (by omega)).trans ?_
  exact hu.sum_le_tsum _ fun i _ =>
    (mul_nonneg hr (abs_nonneg _)).trans (he _ (by omega))

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {a : ℕ → ℝ≥0} {n k : ℕ} {b d e c C H : ℝ}

def cdfTailCost (b d e c C H : ℝ) (k : ℕ) :=
  levelTail (fun j => meanScale b e c C H*cdfLevelBound b d c C H j) k

theorem CenteredSplits.sqrt_le_cdfTailCost {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b e c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hbd : b < √2*d) (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    (hk : ScaleBracket d n k) {x : I} {v : ℝ}
    (hv : Tendsto (fun j => levelIntegral (binaryMass (meanPosteriorLaw a y)) j x)
      atTop (𝓝 v)) :
    √(n:ℝ)*|v-levelIntegral (binaryMass (meanPosteriorLaw a y)) (k+1) x| ≤
      cdfTailCost b d e c C H k :=
  letI : IsProbabilityMeasure (meanPosteriorLaw a y) :=
    isProbabilityMeasure_meanTreeLaw (updatedNodeShape (symmetricShapes a) y)
  abs_sub_levelIntegral_le_levelTail ((cdfLevelBound_summable hb.1 hd.1 hbd c C H).mul_left _)
    (binaryMass_add _) hv (sqrt_nonneg _)
    (fun _ hj => hu.sqrt_le_meanScale (binaryFlow_meanPosteriorLaw (h.positive_shape hc) y) h
      hb he hd hc hC hh hn hk hj x)

end NonparametricBayes

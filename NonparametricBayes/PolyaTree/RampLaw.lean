/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DyadicIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Recovering a distribution function by cell ramps
Castillo (2017), Theorem 2, p. 2079. The expectation identity
holds for any interval law. Convergence to the closed lower
interval mass uses no atom at the evaluation point.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset
open scoped unitInterval Topology
namespace NonparametricBayes

def rampAt (x : I) (j : ℕ) (y : I) := dyadicRamp (pathNode (dyadicCode y) j) x

theorem measurable_rampAt (x : I) (j : ℕ) : Measurable (rampAt x j) := by
  unfold rampAt dyadicRamp dyadicUnitRamp
  simp_rw [wordIndex_eq_binIndex,length_pathNode_eq]
  have h := measurable_binIndex j
  fun_prop

theorem tendsto_rampAt {x y : I} (hne : y ≠ x) :
    Tendsto (fun j => rampAt x j y) atTop (𝓝 ((Iic x).indicator (1 : I → ℝ) y)) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hne with h|h
  · have hp : 0 < (x:ℝ)-y := sub_pos.mpr h
    filter_upwards [(ht.const_mul_atTop hp).eventually (eventually_ge_atTop 1)] with j hj
    rw [indicator_of_mem (show y ∈ Iic x from h.le),Pi.one_apply,
      rampAt,dyadicRamp,length_pathNode_eq,wordIndex_eq_binIndex,dyadicUnitRamp_eq_one]
    linarith [(binIndex_range y j).1]
  have hp : 0 < (y:ℝ)-x := sub_pos.mpr h
  filter_upwards [(ht.const_mul_atTop hp).eventually (eventually_ge_atTop 1)] with j hj
  rw [indicator_of_notMem (show y ∉ Iic x from h.not_ge),
    rampAt,dyadicRamp,length_pathNode_eq,wordIndex_eq_binIndex,dyadicUnitRamp_eq_zero]
  linarith [(binIndex_range y j).2]

theorem level_sum_integral (Q : Measure I) [IsFiniteMeasure Q] (j : ℕ) (w : List Bool → ℝ) :
    (∑ l ∈ binaryLevel j, binaryMass (Q.map dyadicCode) l*w l) =
      ∫ y, w (pathNode (dyadicCode y) j) ∂Q := by
  let S := fun l => dyadicCode ⁻¹' binaryCell l
  have hs (l) : MeasurableSet (S l) :=
      measurableEmbedding_dyadicCode.measurable (measurableSet_binaryCell l)
  let F := fun l => (S l).indicator (fun _ => w l)
  have hi (l) : Integrable (F l) Q := (integrable_const _).indicator (hs l)
  have he (y : I) : w (pathNode (dyadicCode y) j) = ∑ l ∈ binaryLevel j, F l y := by
    have hh : pathNode (dyadicCode y) j ∈ binaryLevel j :=
        mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq _ _)
    rw [sum_eq_single_of_mem _ hh]
    · have hy : y ∈ S (pathNode (dyadicCode y) j) := by
        change pathNode (dyadicCode y) _ = _
        rw [length_pathNode_eq]
      exact (indicator_of_mem hy (fun _ => w (pathNode (dyadicCode y) j))).symm
    intro l hl hne
    apply indicator_of_notMem
    intro hy
    change pathNode (dyadicCode y) l.length = l at hy
    rw [mem_binaryLevel_iff_length_eq.mp hl] at hy
    exact hne hy.symm
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => hi l)]
  refine sum_congr rfl fun l _ => ?_
  rw [binaryMass,measureReal_def,Measure.map_apply measurableEmbedding_dyadicCode.measurable
    (measurableSet_binaryCell l),show F l = (S l).indicator (fun _ => w l) from rfl,integral_indicator (hs l),
    setIntegral_const,smul_eq_mul]
  rfl

theorem tendsto_levelIntegral_cdf (Q : Measure I) [IsFiniteMeasure Q] (x : I)
    (hx : Q {x} = 0) :
    Tendsto (fun j => levelIntegral (binaryMass (Q.map dyadicCode)) j x) atTop
      (𝓝 (Q.real (Iic x))) := by
  have he (j : ℕ) : levelIntegral (binaryMass (Q.map dyadicCode)) j x =
      ∫ y, rampAt x j y ∂Q := level_sum_integral Q j (fun l => dyadicRamp l x)
  have hn : ∀ᵐ y ∂Q, y ≠ x := by
    rw [ae_iff]
    simpa only [not_not,ofPred_eq_eq_singleton] using hx
  simp_rw [he]
  rw [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (F := rampAt x) (fun _ => 1)
    (fun j => (measurable_rampAt x j).aestronglyMeasurable) (integrable_const _) ?_
    (hn.mono fun _ h => tendsto_rampAt h)
  intro j
  apply ae_of_all
  intro y
  obtain ⟨h,h'⟩ := dyadicRamp_mem_Icc_zero (pathNode (dyadicCode y) j) x
  rw [Real.norm_eq_abs,rampAt,abs_of_nonneg h]
  exact h'

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.WeightedSequence
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Measurable realizations of weighted weak limits
GV (2017), Theorem 12.16, p. 385. A sufficient condition for norm convergence on a single probability space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {J : Type*}

theorem encode_eq_indicator (w : J → ℝ≥0) (x : J → ℝ) (i : J) :
    encode w x i = {z | finiteEnergy w z}.indicator (fun z => √(w i:ℝ)*z i) x := by
  by_cases hx : finiteEnergy w x
  · rw [encode_apply hx,indicator_of_mem (show x ∈ {z | finiteEnergy w z} from hx)]
  rw [indicator_of_notMem (show x ∉ {z | finiteEnergy w z} from hx),encode,dite_eq_right hx]
  rfl

theorem stronglyMeasurable_encode [Countable J] (w : J → ℝ≥0) : StronglyMeasurable (encode w) := by
  classical
  let F := fun s : Finset J => fun x => ∑ i ∈ s, lp.single 2 i (encode w x i) (E := fun _ => ℝ)
  have hm (s : Finset J) : StronglyMeasurable (F s) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
    have h : Measurable (fun x => encode w x i) := by
      simp_rw [encode_eq_indicator]
      exact (measurable_const.mul (measurable_pi_apply i)).indicator
          (measurableSet_setOf_finiteEnergy w)
    exact (lp.singleContinuousLinearMap ℝ (fun _ : J => ℝ) 2 i).continuous.stronglyMeasurable
      |>.comp_measurable h
  refine stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun x => ?_)
  exact lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (encode w x)

theorem encode_tendsto {A : Type*} {l : Filter A}
    {w : J → ℝ≥0} {X : A → J → ℝ} {x : J → ℝ}
    {b : J → ℝ} (hb : Summable b) (hx : finiteEnergy w x)
    (hX : ∀ᶠ a in l, finiteEnergy w (X a)) (hc : ∀ i, Tendsto (fun a => X a i) l (𝓝 (x i)))
    (h : ∀ᶠ a in l, ∀ i, (w i:ℝ)*(X a i-x i)^2 ≤ b i) :
    Tendsto (fun a => encode w (X a)) l (𝓝 (encode w x)) := by
  have hs : Tendsto (fun a => ∑' i, (w i:ℝ)*(X a i-x i)^2) l (𝓝 (∑' _ : J, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hb ?_ ?_
    · intro i
      simpa using (((hc i).sub_const (x i)).pow 2).const_mul (w i:ℝ)
    filter_upwards [h] with a ha i
    rw [Real.norm_of_nonneg (by positivity)]
    exact ha i
  rw [tsum_zero] at hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := hs.sqrt
  rw [sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hX] with a ha
  rw [← distance_sq ha hx,sqrt_sq dist_nonneg]

variable [Countable J] [MeasurableSpace (Space J)] [BorelSpace (Space J)]

/-- The law `P` on sequences, carried to the weighted sequence space by the encoding with weights
`w`. -/
def encodedLaw (w : J → ℝ≥0) (P : Measure (J → ℝ)) [IsProbabilityMeasure P] :
    ProbabilityMeasure (Space J) :=
  ⟨P.map (encode w),(Measure.isProbabilityMeasure_map_iff
    (stronglyMeasurable_encode w).measurable.aemeasurable).mpr inferInstance⟩

end NonparametricBayes.WhiteNoise

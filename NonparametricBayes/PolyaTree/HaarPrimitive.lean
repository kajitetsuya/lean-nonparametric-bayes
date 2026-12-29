/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DyadicIntegral
public import NonparametricBayes.PolyaTree.MultiscaleShapes
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Integration from weighted sequences to continuous paths
Castillo (2017), Theorem 2, p. 2079 and discussion on p. 2081.
Use the admissible weight j+1. The geometric decay of the
tent heights makes the series uniformly summable.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped unitInterval Topology
namespace NonparametricBayes

def primitiveWeight (l : List Bool) := (l.length+1:ℝ)

def tentMajorant (j : ℕ) := (j+1:ℝ)/(2*(√2)^j)

def haarPrimitive (z : List Bool → ℝ) (x : I) := ∑' j, tentLevel z j x

theorem primitiveWeight_pos (l : List Bool) : 0 < primitiveWeight l := by
  unfold primitiveWeight
  positivity

theorem tendsto_primitiveWeight_grows : Tendsto (fun j : ℕ => (j+1:ℝ)/√(j:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  change √(j:ℝ) ≤ _
  rw [le_div_iff₀ (by positivity),mul_self_sqrt (Nat.cast_nonneg _)]
  linarith

theorem weightedNull_primitiveWeight : WeightedNull primitiveWeight haarEnvelope :=
  weightedNull_of_growth (w := fun j => (j+1:ℝ)) (fun _ => by positivity)
      tendsto_primitiveWeight_grows

theorem tentMajorant_summable : Summable tentMajorant := by
  have hd : (√2)⁻¹ ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two⟩
  convert priorScale_summable hd 1 (1/2) using 1
  funext j
  rw [tentMajorant,priorScale,inv_pow,sqrt_one]
  ring

theorem WeightedNull.exists_envelope {J : Type*} {z w : J → ℝ}
    (hz : WeightedNull w z) (hw : ∀ i, 0 < w i) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, |z i| ≤ K*w i := by
  have hs : {i | ¬ dist (z i / w i) 0 < 1}.Finite :=
    Metric.tendsto_nhds.mp hz 1 zero_lt_one
  obtain ⟨K,hK⟩ := (hs.image (fun i => |z i/w i|)).bddAbove
  refine ⟨max K 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro i
  rw [← div_le_iff₀ (hw i),← abs_of_pos (hw i),← abs_div]
  by_cases hi : dist (z i/w i) 0 < 1
  · rw [Real.dist_eq,sub_zero] at hi
    exact hi.le.trans (le_max_right _ _)
  exact (hK ⟨i,hi,rfl⟩).trans (le_max_left _ _)

variable {z : List Bool → ℝ}

theorem norm_tentLevel_le_tentMajorant {K : ℝ} (h : ∀ l, |z l| ≤ K*primitiveWeight l) (j : ℕ)
    (x : I) :
    ‖tentLevel z j x‖ ≤ K * tentMajorant j := by
  rw [Real.norm_eq_abs,tentMajorant,← mul_div_assoc]
  exact abs_tentLevel_le (fun l hl => by simpa only [primitiveWeight,hl] using h l) x

theorem WeightedNull.tent_summable (h : WeightedNull primitiveWeight z) (x : I) :
    Summable (fun j => tentLevel z j x) := by
  obtain ⟨K,_,hk⟩ := h.exists_envelope primitiveWeight_pos
  exact Summable.of_norm_bounded (tentMajorant_summable.mul_left K)
    (fun j => norm_tentLevel_le_tentMajorant hk j x)

theorem WeightedNull.continuous_primitive (h : WeightedNull primitiveWeight z) :
    Continuous (haarPrimitive z) := by
  obtain ⟨K,_,hk⟩ := h.exists_envelope primitiveWeight_pos
  exact continuous_tsum (continuous_tentLevel z) (tentMajorant_summable.mul_left K)
    (norm_tentLevel_le_tentMajorant hk)

theorem WeightedNull.tendsto_levelIntegral {q : List Bool → ℝ}
    (hz : WeightedNull primitiveWeight (haarMass q)) (h : ∀ l, q (false::l)+q (true::l) = q l)
    (x : I) : Tendsto (fun j => levelIntegral q j x) atTop
      (𝓝 (q []*(x:ℝ)+haarPrimitive (haarMass q) x)) := by
  simp_rw [levelIntegral_sum h]
  exact tendsto_const_nhds.add (hz.tent_summable x).hasSum.tendsto_sum_nat

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PathSupremum
public import NonparametricBayes.PolyaTree.DepthTail

/-! # Converting all split errors to a density bound
Castillo (2017), Theorem 1, p. 2078. Finite-prefix densities
converge almost everywhere. The bound is uniform in depth and
passes to any versions of the two densities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal
namespace NonparametricBayes

def depthConstant (b C H : ℝ) :=
  2*C*(H*(4+(1-b)⁻¹))*exp (2*(C*(1-b)⁻¹+H*(4+(1-b)⁻¹)))

variable {P Q : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a : ℕ → ℝ≥0} {b c C H : ℝ} {m : ℕ}

theorem RegularTree.densityClose_uniformPaths (h : RegularTree P a b c C)
    (hb : 0 < b) (hu : b < 1) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (hp : P ≪ uniformPaths Bool) (hq : Q ≪ uniformPaths Bool)
    {u : SplitArray} (hf : BinaryFlow (binaryMass Q) (fun l => u l false))
    (ht : u ∈ splitTube P b H m) :
    DensityClose (uniformPaths Bool) P Q (depthConstant b C H*b^m) := by
  apply densityClose_of_prefix hp hq
  intro l
  let d := fun i : ℕ => C*b^i
  let e := fun i => H*depthWidth b m i
  let K := 4+(1-b)⁻¹
  have hk : 0 ≤ K := by unfold K; have := sub_pos.mpr hu;positivity
  have hd (i : ℕ) : 0 ≤ d i := by unfold d;positivity
  have he (i : ℕ) : 0 ≤ e i := mul_nonneg hh (depthWidth_pos hb m i).le
  have hs : ∑ i ∈ range l.length, e i ≤ H*K*b^m := by
    unfold e
    rw [← Finset.mul_sum,mul_assoc,mul_comm K]
    exact mul_le_mul_of_nonneg_left (depthWidth_sum_le hb hu m _) hh
  have hv : ∑ i ∈ range l.length, d i ≤ C*(1-b)⁻¹ := by
    unfold d
    rw [← Finset.mul_sum]
    have ha := hasSum_geometric_of_lt_one hb.le hu
    exact mul_le_mul_of_nonneg_left
      ((ha.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ha.tsum_eq) hc
  have hm : ∑ i ∈ range l.length, 2*(d i+e i) ≤ 2*(C*(1-b)⁻¹+H*K) := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add hv (hs.trans ?_)) zero_le_two
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb.le hu.le)
  refine ((binaryFlow_binaryMass P).uniform_le hf hc
    (fun j => by rw [mul_comm];exact (h j).2.1)
    hd he (fun j => (h j).2.2.1) (fun j => ht j) l).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
    (exp_le_exp.mpr hm) (exp_pos _).le (by positivity)).trans_eq ?_
  unfold depthConstant K
  ring

end NonparametricBayes

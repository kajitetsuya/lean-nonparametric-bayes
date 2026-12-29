/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.PartitionExpansion
public import NonparametricBayes.Dirichlet.PartitionEquiv

/-! # Normalized posterior partition weights
GV (2017), Proposition 5.2, pp. 103–104. A zero block mass
forces a zero marked integral. No positive lower bound on
individual block integrals is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {n : ℕ} {X : Type*} [MeasurableSpace X]
    {α : Measure X} {f : Fin n → X → ℝ≥0∞} {g : X → ℝ≥0∞}

theorem blockFactor_measurable (hf : ∀ i, Measurable (f i)) (p : ClassPlan n) (j : Fin n) :
    Measurable (blockFactor p f j) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  by_cases he : p.root i = j
  · simpa only [he,ite_true] using hf i
  simp only [he,ite_false]
  exact measurable_const

theorem scaled_block_ratio_eq {u v a : ℝ≥0∞} (h : u*a ≠ ∞) (hz : u = 0 → v = 0) :
    v*a = (u*a)*(v/u) := by
  by_cases h0 : u = 0
  · simp [h0,hz h0]
  by_cases ha : a = 0
  · simp [ha]
  have ht : u ≠ ∞ := by
    intro he
    exact h (by rw [he,ENNReal.top_mul ha])
  rw [mul_comm _ (v/u),← mul_assoc,ENNReal.div_mul_cancel h0 ht]

def blockMean (α : Measure X) (p : ClassPlan n) (f : Fin n → X → ℝ≥0∞)
    (g : X → ℝ≥0∞) (j : Fin n) :=
  (∫⁻ x, g x * blockFactor p f j x ∂α) / (∫⁻ x, blockFactor p f j x ∂α)

theorem price_mark_eq (hf : ∀ i, Measurable (f i)) {p : ClassPlan n}
    (hp : planPrice α p f ≠ ∞) (g : X → ℝ≥0∞) (j : p.Label) :
    planPrice α p (joinFactor g f j) = planPrice α p f * blockMean α p f g j := by
  let a := ((classSize p j - 1).factorial : ℝ≥0∞) *
    ∏ i ∈ Finset.univ.erase j.val, blockPrice α p f i
  have he : planPrice α p f = (∫⁻ x, blockFactor p f j x ∂α)*a := by
    rw [planPrice,← Finset.mul_prod_erase _ _ (Finset.mem_univ j.val)]
    conv_lhs => lhs; rw [blockPrice,ite_eq_left j.property]
    unfold a
    ac_rfl
  have hu : planPrice α p (joinFactor g f j) = (∫⁻ x, g x * blockFactor p f j x ∂α)*a := by
    have hs : (∏ i ∈ Finset.univ.erase j.val, blockPrice α p (joinFactor g f j) i) =
        ∏ i ∈ Finset.univ.erase j.val, blockPrice α p f i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hn := (Finset.mem_erase.mp hi).1.symm
      simp only [blockPrice,blockFactor_join,j.property,hn,ite_false,one_mul]
    rw [planPrice,← Finset.mul_prod_erase _ _ (Finset.mem_univ j.val),hs]
    conv_lhs => lhs; rw [blockPrice,ite_eq_left j.property];simp only [blockFactor_join,j.property,ite_true]
    unfold a
    ac_rfl
  rw [hu,he,blockMean]
  refine scaled_block_ratio_eq (he ▸ hp) ?_
  intro hz
  have hn := (lintegral_eq_zero_iff (blockFactor_measurable hf p j)).mp hz
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hn] with x hx using by simp [hx]

def mixturePartitionWeight (α : Measure X) (f : Fin n → X → ℝ≥0∞) (p : ClassPlan n) :=
  planPrice α p f / clusterSum α n f

theorem sum_partitionWeight (hz : clusterSum α n f ∈ Ioo (0:ℝ≥0∞) ∞) :
    ∑ p, mixturePartitionWeight α f p = 1 := by
  simp only [mixturePartitionWeight,div_eq_mul_inv,← Finset.sum_mul,← clusterSum_partitions]
  exact ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne

theorem clusterSum_weighted (hf : ∀ i, Measurable (f i)) (g : X → ℝ≥0∞)
    (hz : clusterSum α n f ∈ Ioo (0:ℝ≥0∞) ∞) :
    clusterSum α (n+1) (Fin.cons g f) =
      ((∫⁻ x, g x ∂α) + ∑ p : ClassPlan n, mixturePartitionWeight α f p *
        ∑ j : p.Label, (classSize p j : ℝ≥0∞) * blockMean α p f g j) * clusterSum α n f := by
  have ht (p : ClassPlan n) : planPrice α p f ≠ ∞ := by
    have he := hz.2.ne
    rw [clusterSum_partitions] at he
    exact ENNReal.sum_ne_top.mp he p (Finset.mem_univ _)
  rw [clusterSum_partitions α (Fin.cons g f),planPrice_sum_cons,
    ← clusterSum_partitions, add_mul, Finset.sum_comm,Finset.sum_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [← planPrice_sum_attach, mul_right_comm (mixturePartitionWeight α f p),mixturePartitionWeight,
    ENNReal.div_mul_cancel hz.1.ne' hz.2.ne,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [planPrice_eq_classSize,price_mark_eq hf (ht p),mul_left_comm]

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitMixture

/-! # A second moment bound on a mixture likelihood
GV (2017), Theorem 10.3, pp. 272–274. The number of all-true
columns is the likelihood of the alternative mixture. It has
mean one and second moment at most two for every sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
namespace NonparametricBayes.BitModel

def hitFlag (n i : ℕ) := (hit n i).indicator (1 : (Fin n → Point) → ℝ≥0∞)

theorem measurable_hitFlag (n i : ℕ) : Measurable (hitFlag n i) :=
  measurable_const.indicator (measurableSet_hit n i)

theorem hits_mean_eq_one (n : ℕ) : (∫⁻ x, hits n x ∂sampleLaw base n) = 1 := by
  have he (i) : (∫⁻ x, hitFlag n i x ∂sampleLaw base n) = ((2:ℝ≥0∞)^n)⁻¹ := by
    rw [hitFlag,lintegral_indicator_one (measurableSet_hit _ _),hit_mass_eq]
  change (∫⁻ x, ∑ i ∈ columns n, hitFlag n i x ∂sampleLaw base n) = _
  rw [lintegral_finsetSum _ (fun i _ => measurable_hitFlag _ _)]
  simp_rw [he]
  rw [sum_const,nsmul_eq_mul,columns,card_range,Nat.cast_pow,Nat.cast_ofNat,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness)]

theorem flag_second_le (n i j : ℕ) :
    (∫⁻ x, hitFlag n i x*hitFlag n j x ∂sampleLaw base n) ≤
      (if i = j then ((2:ℝ≥0∞)^n)⁻¹ else 0) + ((2:ℝ≥0∞)^n)⁻¹*((2:ℝ≥0∞)^n)⁻¹ := by
  have he (x) : hitFlag n i x*hitFlag n j x =
      (hit n i ∩ hit n j).indicator (1 : (Fin n → Point) → ℝ≥0∞) x := by
    by_cases hi : x ∈ hit n i <;> by_cases hj : x ∈ hit n j <;> simp [hitFlag,hi,hj]
  simp_rw [he]
  rw [lintegral_indicator_one ((measurableSet_hit _ _).inter (measurableSet_hit _ _))]
  by_cases h : i = j
  · subst j
    rw [inter_self,hit_mass_eq,ite_eq_left rfl]
    exact le_self_add
  rw [hit_pair_eq n h,ite_eq_right h,zero_add]

theorem hits_second_le (n : ℕ) : (∫⁻ x, (hits n x)^2 ∂sampleLaw base n) ≤ 2 := by
  let p := ((2:ℝ≥0∞)^n)⁻¹
  have he : (∑ _i ∈ columns n, p) = 1 := by
    rw [sum_const,nsmul_eq_mul,columns,card_range,Nat.cast_pow,Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  have hu (i) (hi : i ∈ columns n) :
      (∫⁻ x, hitFlag n i x * hits n x ∂sampleLaw base n) ≤ p+p := by
    have hr (x) : hitFlag n i x * hits n x = ∑ j ∈ columns n, hitFlag n i x*hitFlag n j x :=
      Finset.mul_sum _ _ _
    simp_rw [hr]
    rw [lintegral_finsetSum (f := fun j x => hitFlag n i x * hitFlag n j x) _ (fun j _ => (measurable_hitFlag _ _).mul (measurable_hitFlag _ _))]
    refine (sum_le_sum (fun j _ => flag_second_le n i j)).trans_eq ?_
    change (∑ j ∈ columns n, ((if i = j then p else 0) + p*p)) = _
    rw [sum_add_distrib,← Finset.mul_sum,he,mul_one]
    simp [hi]
  have hr (x) : (hits n x)^2 = ∑ i ∈ columns n, hitFlag n i x * hits n x := by
    rw [sq]
    exact Finset.sum_mul _ _ _
  simp_rw [hr]
  rw [lintegral_finsetSum (f := fun i x => hitFlag n i x * hits n x) _ (fun i _ => (measurable_hitFlag _ _).mul (measurable_hits _))]
  refine (sum_le_sum hu).trans_eq ?_
  rw [sum_add_distrib,he,one_add_one_eq_two]

end NonparametricBayes.BitModel

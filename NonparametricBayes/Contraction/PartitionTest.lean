/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ShellRisk
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Partition complexity from unweighted tests
GV (2017), Theorem 8.14 and (8.14), pp. 203–204. A cell either uses
its unweighted test or is charged directly to the prior. The construction
also permits overlapping sets and arbitrary countable index types.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

/-- Geometric mean bound for the smaller of two costs. -/
theorem min_le_partition_cost (n p δ : ℝ≥0∞) :
    min (n * δ^2) p ≤ (n*p)^(1/2:ℝ) * δ := by
  have he : (δ^2)^(1/2:ℝ) = δ := by
    rw [← ENNReal.rpow_natCast_mul]
    norm_num
  have hh : min (n*δ^2) p ^ 2 ≤ n*p*δ^2 := by
    rw [sq (min (n*δ^2) p),mul_right_comm n p (δ^2)]
    exact mul_le_mul' (min_le_left _ _) (min_le_right _ _)
  have ht := ENNReal.rpow_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),he] at ht
  norm_num at ht
  exact min_le_iff.mpr ht

theorem exists_partition_test {X Θ : Type*} [MeasurableSpace X] {P : Measure X}
    {Q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (Q θ)]
    {U : Set Θ} {n p δ : ℝ≥0∞} (hp : p ≤ n)
    (ht : Testable P Q U (n * δ^2) (δ^2)) :
    ∃ β : ℝ≥0∞, Testable P Q U ((n*p)^(1/2:ℝ) * δ) β ∧
      β * p ≤ (n*p)^(1/2:ℝ) * δ := by
  have hc := min_le_partition_cost n p δ
  rcases le_total (n*δ^2) p with h|h
  · rw [min_eq_left h] at hc
    obtain ⟨f,hm,hu,hf,he⟩ := ht
    refine ⟨δ^2,⟨f,hm,hu,hf.trans hc,he⟩,?_⟩
    rw [mul_comm]
    exact (mul_le_mul' hp le_rfl).trans hc
  rw [min_eq_right h] at hc
  exact ⟨1,⟨fun _ => 0,measurable_const,fun _ => zero_le,by simp,fun _ _ => by simp⟩,
    (one_mul _).le.trans hc⟩

/-- Simultaneous size and prior-integrated miss bounds. One cutoff δ
applies to every member, including zero-mass cells. -/
theorem exists_partition_budgets {I : Type*} [Countable I] {X Θ : Type*} [MeasurableSpace X]
    {P : Measure X} {Q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (Q θ)]
    {U : I → Set Θ} {N p : I → ℝ≥0∞} {δ B : ℝ≥0∞} (hp : ∀ i, p i ≤ N i)
    (ht : ∀ i, Testable P Q (U i) (N i * δ^2) (δ^2))
    (hB : (∑' i, (N i*p i)^(1/2:ℝ)) ≤ B) :
    ∃ α β : I → ℝ≥0∞, (∀ i, Testable P Q (U i) (α i) (β i)) ∧
      (∑' i, α i) ≤ B*δ ∧ (∑' i, β i * p i) ≤ B*δ := by
  choose β hh hu using fun i => exists_partition_test (hp i) (ht i)
  have hs : (∑' i, (N i*p i)^(1/2:ℝ) * δ) ≤ B*δ := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' hB le_rfl
  exact ⟨_,β,hh,hs,(tsum_le_tsum hu).trans hs⟩

end NonparametricBayes

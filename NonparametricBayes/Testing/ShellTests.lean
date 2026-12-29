/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.CountableTests
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # One test for all shells
GV (2017), Theorem D.5, pp. 538–539. Inner endpoints are excluded and
outer endpoints included. Thus no alternative at a shell boundary is lost.
The loss need not induce a topology.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {Θ X : Type*} [MeasurableSpace X]

/-- Shell k runs from strictly above (k+1)ε through (k+2)ε inclusive. -/
def shell (S : Set Θ) (d : Θ → ℝ) (ε : ℝ) (k : ℕ) : Set Θ :=
  {θ | θ ∈ S ∧ ((k : ℝ)+1)*ε < d θ ∧ d θ ≤ ((k : ℝ)+2)*ε}

theorem shell_exists {S : Set Θ} {d : Θ → ℝ} {ε : ℝ} (he : 0 < ε)
    {θ : Θ} (hs : θ ∈ S) {j : ℕ} (hj : 1 ≤ j) (hd : j*ε < d θ) :
    ∃ k : ℕ, θ ∈ shell S d ε k ∧ j ≤ k+1 := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (d θ / ε)
  have hex : ∃ k : ℕ, d θ ≤ ((k : ℝ)+2)*ε :=
    ⟨n,by linarith [(div_lt_iff₀ he).mp hn]⟩
  let k := Nat.find hex
  have hle : d θ ≤ ((k : ℝ)+2)*ε := Nat.find_spec hex
  have hl : ((k : ℝ)+1)*ε < d θ := by
    by_cases h : k = 0
    · rw [h,Nat.cast_zero,zero_add,one_mul]
      exact lt_of_le_of_lt (le_mul_of_one_le_left he.le (by exact_mod_cast hj)) hd
    have hh : ¬ d θ ≤ (((k-1 : ℕ) : ℝ)+2)*ε :=
      Nat.find_min hex (show k-1 < k by omega)
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hh
    linarith
  refine ⟨k,⟨hs,hl,hle⟩,?_⟩
  by_contra! h
  have hh : (k : ℝ)+2 ≤ j := by exact_mod_cast (show k+2 ≤ j by omega)
  exact hd.not_ge (hle.trans (mul_le_mul_of_nonneg_right hh he.le))

/-- One randomized test with distance-dependent miss probability.
The constants for size and power may be chosen independently. -/
theorem exists_shell_test {P : Measure X} {Q : Θ → Measure X} {S : Set Θ} {d : Θ → ℝ}
    {ε : ℝ} (he : 0 < ε) {a b ρ : ℝ≥0∞} (hr : ρ ≤ 1)
    (h : ∀ k, Testable P Q (shell S d ε k)
      (a * ρ^((k+1)^2)) (b * ρ^((k+1)^2))) :
    ∃ φ : X → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≤ 1) ∧
      (∫⁻ x, φ x ∂P) ≤ a * (ρ * (1-ρ)⁻¹) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ θ ∈ S, j*ε < d θ →
        (∫⁻ x, 1 - φ x ∂Q θ) ≤ b * ρ^(j^2) := by
  obtain ⟨φ,hm,hb,ha,ht⟩ := exists_simultaneous_tests h
  refine ⟨φ,hm,hb,ha.trans ?_,?_⟩
  · rw [← ENNReal.tsum_geometric_add_one, ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro k
    exact mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le hr (by nlinarith))
  intro j hj θ hs hd
  obtain ⟨k,hk,hjk⟩ := shell_exists he hs hj hd
  exact (ht k θ hk).trans (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le hr (by gcongr)))

end NonparametricBayes

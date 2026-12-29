/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PrefixRanks
public import NonparametricBayes.DirichletLimit.BridgeBarrier

/-! # Exact change of threshold from cdf sums to integer steps
GV (2017), Corollary 12.4, p. 365. Strict cdf tails are equivalent to hitting an
inclusive integer barrier. One- and two-sided statistics are
treated on the same sorted sample.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Classical
namespace NonparametricBayes.SignWalk

variable {m : ℕ} {t : ℝ}

def corridor (two : Bool) (b : ℕ) :=
  if two then Ioo (-(b:ℤ)) b else Iio (b:ℤ)

def statistic (two : Bool) (z : ℝ) := if two then |z| else z

theorem step_cut_iff (hm : 0 < m) (ht : 0 < t) (k : ℤ) :
    t < (√(2*(m:ℝ)))⁻¹*k ↔ (barrier t m:ℤ) ≤ k := by
  rw [inv_mul_eq_div,lt_div_iff₀ (by positivity)]
  have h : 0 ≤ t*√(2*(m:ℝ)) := by positivity
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [Int.cast_natCast,barrier,← Nat.floor_lt h]
    omega
  exact iff_of_false (not_lt.mpr (le_trans (by exact_mod_cast le_of_not_ge hk : (k:ℝ) ≤ 0) h))
    (by have := barrier_positive t m;omega)

theorem cut_iff (hm : 0 < m) (ht : 0 < t) (two : Bool) (k : ℤ) :
    t < statistic two ((√(2*(m:ℝ)))⁻¹*k) ↔ k ∉ corridor two (barrier t m) := by
  cases two
  · simpa [statistic,corridor] using step_cut_iff hm ht k
  simp only [statistic,ite_true,corridor,mem_Ioo,lt_abs]
  have he := step_cut_iff hm ht (-k)
  rw [Int.cast_neg,mul_neg] at he
  rw [step_cut_iff hm ht]
  constructor
  · rintro (h|h) hu
    · omega
    · have hv := he.mp h
      omega
  intro hu
  by_cases h : (barrier t m:ℤ) ≤ k
  · exact Or.inl h
  exact Or.inr (he.mpr (by omega))

def exceeds {n : ℕ} (two : Bool) (t : ℝ) (x w : Fin n → ℝ) :=
  ∃ z, t < statistic two ((√(n:ℝ))⁻¹*rangeSum x w z)

def signed {n : ℕ} (w : Path n) := fun i => (step (w i):ℝ)

theorem partialSum_eq_prefixSum {n : ℕ} (w : Path n) (k : ℕ) :
    partialSum (signed w) k = (prefixSum w k:ℝ) := by
  unfold partialSum signed prefixSum
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero]

theorem hit_iff (hm : 0 < m) (ht : 0 < t) (two : Bool)
    {x : Fin (2*m) → ℝ} (hx : Function.Injective x)
    {w : Path (2*m)} (hw : prefixSum w (2*m) = 0) :
    exceeds two t x (signed w) ↔
      ¬ survives (corridor two (barrier t m)) 0 (w ∘ Tuple.sort x) := by
  have he (z : ℝ) (k : ℕ)
      (hz : rangeSum x (signed w) z = partialSum (signed w ∘ Tuple.sort x) k) :
      t < statistic two ((√(↑(2*m:ℕ):ℝ))⁻¹*rangeSum x (signed w) z) ↔
        prefixSum (w ∘ Tuple.sort x) k ∉ corridor two (barrier t m) := by
    rw [hz,show signed w ∘ Tuple.sort x = signed (w ∘ Tuple.sort x) from rfl,
      partialSum_eq_prefixSum,Nat.cast_mul,Nat.cast_ofNat,cut_iff hm ht]
  simp only [survives,terminal_perm_eq,hw,zero_add,true_and]
  constructor
  · rintro ⟨z,hz⟩ h
    obtain ⟨k,hk,hx⟩ := exists_rangeSum_eq_partialSum x (signed w) z
    exact (he z k hx).mp hz (h k hk)
  intro h
  push Not at h
  obtain ⟨k,hk,hu⟩ := h
  have hx' := rank_range hx (signed w)
  have hz : partialSum (signed w ∘ Tuple.sort x) k ∈ range (rangeSum x (signed w)) :=
    hx'.symm ▸ mem_image_of_mem _ (show k ∈ Iic (2*m) from hk)
  obtain ⟨z,hz⟩ := hz
  exact ⟨z,(he z k hz).mpr hu⟩

end NonparametricBayes.SignWalk

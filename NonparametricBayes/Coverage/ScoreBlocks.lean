/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.LogProfile

/-! # A deterministic block on the effective dimension
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12 and proof pp. 19–26. The same block supplies a score lower bound and can also supply a lower quantile for posterior noise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries Finset
variable {N : ℝ}

def halfBlock (N : ℝ) := ⌊N/2⌋₊

theorem half_size_bounds (hN : 4 ≤ N) :
    N/4 ≤ (halfBlock N:ℝ) ∧ (halfBlock N:ℝ) ≤ N/2 := by
  unfold halfBlock
  exact ⟨by linarith [Nat.lt_floor_add_one (N/2)],Nat.floor_le (by linarith)⟩

theorem block_frequency (hN : 4 ≤ N) {i : ℕ}
    (hi : i ∈ Finset.Ico (halfBlock N) (2*halfBlock N)) :
    N/2 ≤ freq i ∧ freq i ≤ N ∧ log N/2 ≤ log (freq i) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have hl : N/2 ≤ freq i := by
    have ht : (halfBlock N:ℝ) ≤ i := by exact_mod_cast h₁
    unfold freq
    unfold halfBlock at ht
    linarith [Nat.lt_floor_add_one (N/2)]
  have hu : freq i ≤ N := by
    have ht : freq i ≤ 2*(halfBlock N:ℝ) := by unfold freq;exact_mod_cast h₂
    linarith [(half_size_bounds hN).2]
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hs : N ≤ (freq i)^2 := by nlinarith
  have hh := log_le_log (by linarith : 0 < N) hs
  rw [log_pow] at hh
  norm_num at hh
  exact ⟨hl,hu,by linarith⟩

theorem le_block_mass {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hN : 4 ≤ N)
    {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i ∈ Finset.Ico (halfBlock N) (2*halfBlock N), c ≤ f i)
    {m : ℕ} (hm : 2*halfBlock N ≤ m) :
    N/4*c ≤ ∑ i ∈ Finset.range m, f i := by
  have hh := Finset.sum_le_sum hl
  rw [sum_const,Nat.card_Ico,show 2*halfBlock N-halfBlock N = halfBlock N by omega,
    nsmul_eq_mul] at hh
  refine ((mul_le_mul_of_nonneg_right (half_size_bounds hN).1 hc).trans hh).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hm)) (fun _ _ _ => hf _)

variable {k : Seq} {n a p B : ℝ}

def deterministic (k : Seq) (n a : ℝ) (i : ℕ) :=
  log (freq i)*multiplier k n a i^2

theorem effective_le_sum_range (h : mild k p B) (hn : 1 ≤ n) (ha : 0 ≤ a)
    (he : 4 ≤ effective a p n) {m : ℕ} (hm : 2*halfBlock (effective a p n) ≤ m) :
    effective a p n/4 * (log (effective a p n)/2 * (1/(1+B))^2) ≤
      ∑ i ∈ range m, deterministic k n a i := by
  have hl := log_nonneg (show 1 ≤ effective a p n by linarith)
  refine le_block_mass (fun i => mul_nonneg (log_nonneg (freq_ge i)) (sq_nonneg _)) he
    (by positivity) ?_ hm
  intro i hi
  obtain ⟨_,hx,hy⟩ := block_frequency he hi
  have hb := h.pos
  exact mul_le_mul hy (pow_le_pow_left₀ (by positivity)
    (h.one_le_multiplier (zero_lt_one.trans_le hn) ha hx) 2) (sq_nonneg _) (log_nonneg (freq_ge i))

end NonparametricBayes.AdaptiveCredibleBall

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BlockInformation

/-! # Polished bias of every positive maximizing center
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12 and proof pp. 19–26. No upper bound on the norm of the truth is imposed. The bound applies on the common score event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {a p B ρ n A L : ℝ} {k t z : Seq} {M : ℕ}

theorem sum_charge_le {f g : Seq} {K D T : ℝ} {s : Finset ℕ}
    (hK : 0 ≤ K) (hT : 0 < T) (h : ∀ i ∈ s, f i*T ≤ K*g i)
    (hg : ∑ i ∈ s, g i ≤ D*T) :
    ∑ i ∈ s, f i ≤ K*D := by
  have hh := Finset.sum_le_sum h
  rw [← Finset.sum_mul,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_right _ hT
  exact (hh.trans (mul_le_mul_of_nonneg_left hg hK)).trans_eq (mul_assoc _ _ _).symm

def biasPrice (ρ L B A : ℝ) := (3*B^2+L*blockPrice ρ B A)*upperPrice B

theorem tsum_sq_bias_le_biasPrice (h : mild k p B) (hn : 1 ≤ n)
    (hr : 2 ≤ ρ) (hl : 0 ≤ L) (ht : polished t ρ L M)
    (hz : z ∈ goodScore k t n p B A)
    (hm : maximizes k n A (readings k t n z) a) (ha : 0 < a)
    (he : ready (effective a p n) ρ M) :
    ∑' i, bias k t n a i^2 ≤ biasPrice ρ L B A * rateSq a p n := by
  let N := effective a p n
  let m := start N ρ
  have hi := zero_lt_one.trans_le hn
  have hu : 0 < N := by unfold N;linarith [he.1]
  have hx : 0 < N*log N := mul_pos hu (zero_lt_one.trans_le he.2.1)
  have hp : 0 ≤ rateSq a p n := by rw [rate_eq ha.le h.1 hi];positivity
  have hd (j) : infoSum k t n a j ≤ upperPrice B*(N*log N) := by
    rw [← mul_assoc]
    exact infoSum_le_upperPrice h hn hz hm ha he.2.1 j
  have hh : ∑ i ∈ Finset.range (m-1), bias k t n a i^2 ≤
      3*B^2*rateSq a p n*upperPrice B :=
    sum_charge_le (g := info k t n a) (by positivity) hx
      (fun i hh => bias_charge_le h ha.le hi ht.1 (ready_head_le hr he (Finset.mem_range.mp hh)))
      (hd _)
  have hb : ∑ i ∈ window ρ m, t i^2 ≤ blockPrice ρ B A*rateSq a p n*upperPrice B := by
    have hρ : 0 < ρ := by linarith
    refine sum_charge_le (g := info k t n a) (by unfold blockPrice;positivity) hx
      (fun _ h' => sq_mul_effective_le_blockPrice h hi hm.1 hr he t h') ?_
    refine le_trans ?_ (hd ⌊ρ*m⌋₊)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi' => Finset.mem_range.mpr (Finset.mem_Ico.mp hi').2)
      (fun _ _ _ => info_nonneg h hi t a _)
  have hs : Summable fun i => bias k t n a i^2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (bias_sq_le h hi a t) ht.2.1
  rw [← hs.sum_add_tsum_nat_add (m-1)]
  have h₂ : ∑' i : ℕ, bias k t n a (i+(m-1))^2 ≤ ∑' i : ℕ, t (m-1+i)^2 := by
    have hst := ht.2.1.comp_injective (add_right_injective (m-1))
    exact (hs.comp_injective (add_left_injective (m-1))).tsum_le_tsum
      (fun i => by rw [add_comm];exact bias_sq_le h hi a t _) hst
  have h₃ := ht.2.2 m (ready_start hr he).1
  refine (add_le_add hh (h₂.trans (h₃.trans (mul_le_mul_of_nonneg_left hb hl)))).trans_eq ?_
  unfold biasPrice
  ring

end NonparametricBayes.AdaptiveCredibleBall

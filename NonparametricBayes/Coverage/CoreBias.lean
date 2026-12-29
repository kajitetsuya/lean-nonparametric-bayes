/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SurvivingBlock

/-! # A finite block forces exclusion
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The necessary bias inequality uses only the sampling fluctuation and radius at the threshold. The selected regularity can be much larger.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t z : Seq} {p B n β a M ρ u L : ℝ} {K : ℕ}

theorem exists_corePrice_mul_rateSq_le_sum_range (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ha : β ≤ a)
    (hm : 0 < M) (ht : core t M β (effective β p n)) (he : 4 ≤ effective β p n) :
    ∃ m : ℕ, corePrice B β*M*rateSq β p n ≤ ∑ i ∈ Finset.range m, bias k t n a i^2 := by
  let T := effective β p n
  let m := ⌈T⌉₊+halfBlock T
  let d := (1/(1+B))^2*(M*(2*T)^(-(1+2*β)))
  have hp : 0 < T := by unfold T;linarith
  have hu := h.pos
  have hh : ∑ _i ∈ Finset.Ico ⌈T⌉₊ m, d ≤ ∑ i ∈ Finset.range m, bias k t n a i^2 := by
    refine (Finset.sum_le_sum (fun i hi =>
      sq_le_sq_bias h hn hb ha hm ht (le_freq_and_freq_lt_two_mul he hi))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_const,Nat.card_Ico,show m-⌈T⌉₊ = halfBlock T by unfold m;omega,nsmul_eq_mul] at hh
  refine ⟨m,le_trans ?_ ((mul_le_mul_of_nonneg_right (half_size_bounds he).1
    (show 0 ≤ d by unfold d;positivity)).trans hh)⟩
  rw [rate_eq hb.le h.1 (zero_lt_one.trans_le hn)]
  change corePrice B β*M*T^(-2*β) ≤ T/4*d
  unfold corePrice d
  rw [mul_rpow zero_le_two hp.le,show -(1+2*β) = -2*β-1 by ring,
    rpow_sub_one hp.ne']
  apply le_of_eq
  field_simp

theorem notMem_region (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (hm : 0 < M) (hr : 1 ≤ ρ) (he : 4 ≤ effective β p n) (hd : ρ^2 ≤ effective β p n)
    (ht : core t M β (effective β p n)) (hu : u ∈ Ioo (0:ℝ) 1)
    (hl : liftBy β ρ (effective β p n) ≤ a)
    (hz : z ∈ balanced K) (hk : (K:ℝ) ≤ effective (β+1/8) p n)
    (hL : 2*(L^2*radiusPrice B β u + 8*B) < corePrice B β*M*ρ^(span β p)) :
    t ∉ region k n a u L (readings k t n z) := by
  have hT : 1 < effective β p n := by linarith
  obtain ⟨h₁,h₂⟩ := lift_bounds hr hT hd β
  have hx := hk.trans (dimension_anti (hb.le.trans h₁) h.1 hn h₂)
  obtain ⟨m,h₃⟩ := exists_corePrice_mul_rateSq_le_sum_range h hn hb (h₁.trans hl) hm ht he
  intro hi
  have hh := h₃.trans (necessary_bias_le h hn hb h₁ hl hu hz hx hi m)
  have hp := mul_pos (corePrice_pos h.pos β) hm
  have hy := mul_le_mul_of_nonneg_left (rpow_mul_rateSq_le_rateSq hn hb h.1 hr hT hd) hp.le
  have hw := rate_pos (liftBy β ρ (effective β p n)) p (zero_lt_one.trans_le hn)
  linarith only [hy,hh,mul_lt_mul_of_pos_right hL hw]

end NonparametricBayes.AdaptiveCredibleBall

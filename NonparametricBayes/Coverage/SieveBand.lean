/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveCrossing
public import Mathlib.Tactic.Positivity

/-! # All near-oracle models have comparable dimension
Rousseau and Szabó, arXiv:1609.05067v4, Lemma 1, PDF pp. 7 and 69. The finite initial segment uses a reciprocal constant in the lower bound. The label set here contains all positive integers.
-/
@[expose] public section
noncomputable section
open Real Set Filter
namespace NonparametricBayes.SieveCoverage

open scoped Topology
variable {b : ℕ → ℝ} {R k₀ K J : ℕ} {τ v M : ℝ}

def near (b : ℕ → ℝ) (v M : ℝ) (K j : ℕ) :=
  0 < j ∧ b j+j*v ≤ M^2*(b K+K*v)

theorem near_le (hc : crossing b v K) (hv : 0 < v)
    {j : ℕ} (hb : 0 ≤ b j) (h : near b v M K j) :
    (j:ℝ) ≤ 2*M^2*K := by
  apply le_of_mul_le_mul_right _ hv
  linarith only [hb,h.2,mul_le_mul_of_nonneg_left hc.2.1 (sq_nonneg M)]

theorem le_near (hc : crossing b v K) (hg : geometric b R k₀ K τ)
    (hv : 0 < v) (hR : 1 < R) (ht : τ ∈ Ioo (0:ℝ) 1) (hk : 0 < k₀)
    (hJ : k₀ ≤ J) (h₀ : ∀ j, 0 < j → j < k₀ → ∃ i ∈ Icc k₀ J, b i ≤ b j)
    {m : ℕ} (hm : 2*R*M^2*τ^m < 1) {j : ℕ} (h : near b v M K j) :
    K ≤ R^m*J*j := by
  have hj := h.1
  have h₁ : ∃ i, k₀ ≤ i ∧ i ≤ J*j ∧ b i ≤ b j := by
    rcases le_or_gt k₀ j with he|he
    · exact ⟨j,he,Nat.le_mul_of_pos_left j (hk.trans_le hJ),le_rfl⟩
    obtain ⟨i,hi,hb⟩ := h₀ j hj he
    exact ⟨i,hi.1,hi.2.trans (Nat.le_mul_of_pos_right _ hj),hb⟩
  obtain ⟨i,hi,hi',hb⟩ := h₁
  by_contra! hu
  rw [mul_assoc] at hu
  have he := lt_iterated hc hg hv hR ht hk m i hi
    ((Nat.mul_le_mul_left _ hi').trans_lt hu)
  have hp := ht.1
  have hK := hc.1
  have hu' : b i ≤ 2*M^2*K*v := by
    linarith only [hb,h.2,mul_le_mul_of_nonneg_left hc.2.1 (sq_nonneg M),
      show 0 ≤ (j:ℝ)*v by positivity]
  linarith only [he,mul_le_mul_of_nonneg_left hu' (show 0 ≤ (R:ℝ)*τ^m by positivity),
    mul_lt_mul_of_pos_right hm (show 0 < (K:ℝ)*v by positivity)]

theorem exists_band_size_lt (R : ℕ) (M : ℝ) (ht : τ ∈ Ioo (0:ℝ) 1) :
    ∃ m : ℕ, 2*R*M^2*τ^m < 1 := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul (2*R*M^2)
  rw [mul_zero] at hh
  exact (hh.eventually (gt_mem_nhds zero_lt_one)).exists

end NonparametricBayes.SieveCoverage

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SignalIdentity

/-! # An inclusive block entirely below the effective dimension
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Definition 3.2, pp. 8–9 and proof of Theorem 3.6, pp. 19–26. Shift the source's frequencies by one. Work with the original polished tail inequality, including its right endpoint.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
open scoped Topology

def window (ρ : ℝ) (m : ℕ) := Finset.Ico (m-1) ⌊ρ*m⌋₊

def polished (t : Seq) (ρ L : ℝ) (M : ℕ) :=
  t 0 = 0 ∧ (Summable fun i => t i^2) ∧
    ∀ m : ℕ, M ≤ m → (∑' i : ℕ, t (m-1+i)^2) ≤ L*∑ i ∈ window ρ m, t i^2

def start (N ρ : ℝ) := ⌊N/ρ⌋₊

def ready (N ρ : ℝ) (M : ℕ) :=
  4 ≤ N ∧ 1 ≤ log N ∧ (2*ρ)^2 ≤ N ∧ (M:ℝ)*ρ ≤ N

variable {N ρ : ℝ} {M : ℕ}

theorem ready_start (hr : 2 ≤ ρ) (h : ready N ρ M) :
    M ≤ start N ρ ∧ 1 ≤ start N ρ ∧ (start N ρ:ℝ) ≤ N/ρ ∧
      N ≤ 2*ρ*start N ρ := by
  have hp : 0 < ρ := by linarith
  have hn : 0 < N := by linarith [h.1]
  have hu : 2 ≤ N/ρ := (le_div_iff₀ hp).mpr (by nlinarith [h.2.2.1])
  have hl := Nat.lt_floor_add_one (N/ρ)
  unfold start
  exact ⟨Nat.le_floor ((le_div_iff₀ hp).mpr h.2.2.2),
    Nat.le_floor (by push_cast;linarith),Nat.floor_le (by positivity),
    by have hx : N/ρ ≤ 2*(⌊N/ρ⌋₊:ℝ) := by linarith
       linarith [(div_le_iff₀ hp).mp hx]⟩

theorem ready_frequency (hr : 2 ≤ ρ) (h : ready N ρ M)
    {i : ℕ} (hi : i ∈ window ρ (start N ρ)) :
    freq i ≤ N ∧ N ≤ 2*ρ*freq i ∧ log N ≤ 2*log (freq i) := by
  obtain ⟨_,hm,hu,hl⟩ := ready_start hr h
  have hp : 0 < ρ := by linarith
  have hn : 0 < N := by linarith [h.1]
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  have hx : (start N ρ:ℝ) ≤ freq i := by
    unfold freq
    exact_mod_cast (show start N ρ ≤ i+1 by omega)
  have hy : N ≤ 2*ρ*freq i := hl.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hz : freq i ≤ N := by
    have ht : freq i ≤ (⌊ρ*start N ρ⌋₊:ℝ) := by unfold freq;exact_mod_cast hi₂
    exact ht.trans ((Nat.floor_le (by positivity)).trans ((le_div_iff₀' hp).mp hu))
  have ha : 2*ρ ≤ freq i := by nlinarith [h.2.2.1]
  have hb : N ≤ freq i ^ 2 := hy.trans (by nlinarith [freq_ge i])
  have he := log_le_log hn hb
  rw [log_pow] at he
  norm_num at he
  exact ⟨hz,hy,he⟩

theorem ready_head_le (hr : 2 ≤ ρ) (h : ready N ρ M)
    {i : ℕ} (hi : i < start N ρ-1) : freq i ≤ N := by
  have hp : 0 < ρ := by linarith
  have hn : 0 < N := by linarith [h.1]
  have he : freq i ≤ (start N ρ:ℝ) := by unfold freq;exact_mod_cast (show i+1 ≤ start N ρ by omega)
  exact he.trans ((ready_start hr h).2.2.1.trans (div_le_self hn.le (by linarith)))

end NonparametricBayes.AdaptiveCredibleBall

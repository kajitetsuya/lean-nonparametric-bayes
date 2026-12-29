/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SlowVariance
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # Subpower bounds from a single dilation
GV (2017), Theorem 12.17(iv), pp. 386–387. For sequences the half-index is the integer floor. Only this ratio is needed for the lower-bound argument.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {A : ℕ → ℝ} {δ : ℝ}

theorem slow.tendsto_half (h : slow A) :
    Tendsto (fun n : ℕ => A (n/2)/A n) atTop (𝓝 1) := by
  refine (h (1/2) (by norm_num)).congr fun n => ?_
  rw [show (1/2:ℝ)*n = (n:ℝ)/(↑(2:ℕ):ℝ) by push_cast;ring,Nat.floor_div_eq_div]

theorem exists_dyadic_growth (hd : 0 < δ) (h : ∀ᶠ n in atTop, A n ≤ (2:ℝ)^δ*A (n/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → A n ≤ C*(n:ℝ)^δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨B,hB⟩ := ((Set.finite_Iic (N+2)).image A).bddAbove
  let C := max 1 B
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hh : n ≤ N+2
    · have hu : A n ≤ B := hB ⟨n,hh,rfl⟩
      exact (hu.trans (le_max_right 1 B)).trans
        (le_mul_of_one_le_right hc.le (Real.one_le_rpow (by exact_mod_cast hn) hd.le))
    have he : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    calc
      _ ≤ (2:ℝ)^δ*A (n/2) := hN n (by omega)
      _ ≤ (2:ℝ)^δ*(C*((n/2:ℕ):ℝ)^δ) :=
        mul_le_mul_of_nonneg_left (ih (n/2) (by omega) (by omega)) (by positivity)
      _ = C*(2*((n/2:ℕ):ℝ))^δ := by rw [mul_rpow (by norm_num) (by positivity)];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) he hd.le) hc.le

theorem slow.exists_subpower (h : slow A) (hp : ∀ᶠ n in atTop, 0 < A n) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → A n ≤ C*(n:ℝ)^δ := by
  refine exists_dyadic_growth hd ?_
  have ht := h.tendsto_half.inv₀ one_ne_zero
  rw [inv_one] at ht
  have hm : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop (i*2)).mono fun n hn => by omega
  filter_upwards [hm.eventually hp,ht.eventually (gt_mem_nhds (one_lt_rpow one_lt_two hd))]
    with n hn he
  rw [inv_div] at he
  exact (div_le_iff₀ hn).mp he.le

theorem slow.inverse (h : slow A) : slow (fun n => (A n)⁻¹) := by
  intro a ha
  have ht := (h a ha).inv₀ one_ne_zero
  rw [inv_one] at ht
  exact ht.congr fun _ => by rw [inv_div,inv_div_inv]

end NonparametricBayes.WhiteNoise

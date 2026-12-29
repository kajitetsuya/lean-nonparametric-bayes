/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BlockVariance

/-! # Polynomial growth prevents matching
GV (2017), Theorem 12.17(iv), pp. 386–387. The argument applies even at the prior compatibility boundary whenever the functional exists.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {c t : ℕ → ℝ} {r d D : ℝ}

theorem growth_impossible {A : ℕ → ℝ} (ha : slow A) (hp : ∀ᶠ n in atTop, 0 < A n)
    (hd : 0 < d) (hD : 0 < D) {k : ℕ} (hk : 0 < k)
    (hl : ∀ᶠ M : ℕ in atTop, (M:ℝ)^d ≤ D*A ((2*M)^k)) : False := by
  let δ := d/(2*k)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨C,hC,hc⟩ := ha.exists_subpower hp hδ
  have ht := (tendsto_rpow_atTop (show 0 < d/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hm,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hl.and (ht.eventually (eventually_gt_atTop (D*C*2^(d/2)))))).exists
  have he : ((((2*M)^k:ℕ):ℝ))^δ = 2^(d/2)*(M:ℝ)^(d/2) := by
    push_cast
    rw [← rpow_natCast_mul (by positivity),show (k:ℝ)*δ=d/2 by unfold δ;field_simp,
      mul_rpow (by norm_num) (by positivity)]
  have hx := h₁.trans (mul_le_mul_of_nonneg_left (hc _ (by positivity)) hD.le)
  rw [he,show (M:ℝ)^d = (M:ℝ)^(d/2)*(M:ℝ)^(d/2) by
    rw [← rpow_add (by positivity)]; ring_nf] at hx
  change D*C*2^(d/2) < (M:ℝ)^(d/2) at h₂
  nlinarith only [hx,mul_lt_mul_of_pos_right h₂ (show 0 < (M:ℝ)^(d/2) by positivity)]

theorem polynomial_obstruction (hr : 0 < r) (hc : compatible c (powerPrior r))
    (hd : 0 < d) (hD : 0 < D)
    (he : ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^d ≤ D*((i:ℝ)+1)*c i^2)
    (ht : Tendsto (fun n => gap c (powerPrior r) (noise n) t) atTop (𝓝 0)) : False := by
  have h : c ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := he.exists
    simp only [hz,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),mul_zero] at hi
    exact (not_lt_of_ge hi) (by positivity)
  have ha := (stable_variance (power_pos r) hc h ht).slowly
  have hp : ∀ᶠ n in atTop, 0 < effective c (powerPrior r) n :=
    (eventually_gt_atTop 0).mono fun _ hn => (functional_positive (power_pos r) hc h hn).2
  obtain ⟨k,hk⟩ := exists_nat_gt (2*r)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  refine growth_impossible ha hp hd (show 0 < 4*D by positivity) hk' ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with M hM hm
  have hl := le_block (c := c) hm hD hd (fun i hi => hN i (hM.trans hi))
  have hu := visible_sum_le (M := M) (n := (2*M)^k) hc (by positivity)
    (fun i hi => one_div_two_le_gain hk.le hm (Finset.mem_Ico.mp hi).2)
  exact (hl.trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq (by ring)

end NonparametricBayes.WhiteNoise

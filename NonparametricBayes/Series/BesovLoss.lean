/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovProfile

/-! # Synthesis error from a deterministic two-scale profile
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3 and (22), PDF pp. 10–11. The number of levels
through the high cutoff is logarithmic. Charging every one the
same upper bound covers the elbow without a separate limit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries

def lossConstant (C M b u : ℝ) :=
  C + (1+b/log 2)*(C*(9*M+2)) + C*(9*M+1)*(∑' j, dyad j^(-u))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ψ : Option Wave → E} {s p P M C R n a b r : ℝ} {g f : Coeff}

omit [CompleteSpace E] in
theorem Profile.level_sum (h : Profile s n a b R g f) (hg : Envelope s p M g)
    (hp : 1 ≤ p) (hl : p ≤ P) (hψ : Synthesis ψ P C) (hn : 1 ≤ n) (hr : 0 ≤ R)
    (ha : Balanced s p P r a b) (he : 0 < residual s p P) :
    Summable (fun l => ‖level ψ (f-g) l‖) ∧
    (∑' l, ‖level ψ (f-g) l‖) ≤
      (firstAbove (n^b):ℝ) * (C*(9*M+2)*(1+R)*n^(-r)) +
        C*(9*M+1)*n^(-r)*(∑' j, dyad j^(-residual s p P)) := by
  let m := firstAbove (n^b)
  let F := fun l => ‖level ψ (f-g) l‖
  have ht := h.tail_le hg hp hl hψ hn ha he
  have hs := (dyad_summable he).mul_left (C*(9*M+1)*n^(-r))
  have hu : Summable (fun j => F (j+m)) := by
    refine hs.of_norm_bounded fun j => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ F (j+m) from norm_nonneg _)]
    exact ht j
  have hx : Summable F := (summable_nat_add_iff m).mp hu
  refine ⟨hx,?_⟩
  change (∑' l, F l) ≤ _
  rw [← hx.sum_add_tsum_nat_add m]
  refine add_le_add ?_ ((hu.tsum_le_tsum ht hs).trans_eq tsum_mul_left)
  refine (Finset.sum_le_sum (fun i hi =>
    h.head_le hg hp hl hψ (zero_lt_one.trans_le hn) hr ha (Finset.mem_range.mp hi))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem Profile.norm_synth_le_lossConstant (h : Profile s n a b R g f) (hg : Envelope s p M g)
    (hp : 1 ≤ p) (hl : p ≤ P) (hψ : Synthesis ψ P C) (hn : 1 ≤ n) (hL : 1 ≤ log n)
    (hr : 0 ≤ R) (ha : Balanced s p P r a b) (he : 0 < residual s p P) :
    ‖synth ψ f-synth ψ g‖ ≤ lossConstant C M b (residual s p P) * log n * (1+R)*n^(-r) := by
  have hc := hψ.1
  have hm := hg.1
  have hx := zero_lt_one.trans_le hn
  have hb := ha.2.1.trans_le ha.2.2.1
  obtain ⟨hs,hu⟩ := h.level_sum hg hp hl hψ hn hr ha he
  have ht := hψ.summable_level (by linarith : 0 < p) hl hg he
  have hf : Summable (level ψ f) := ((Summable.of_norm hs).add ht).congr fun l => by simp [level_sub]
  rw [synth,synth,add_sub_add_comm,← sub_smul,← hf.tsum_sub ht]
  simp_rw [← level_sub]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl
    ((norm_tsum_le_tsum_norm hs).trans hu)).trans ?_)
  rw [norm_smul,Real.norm_eq_abs]
  have hm₀ : |f none-g none| *‖ψ none‖ ≤ C*log n*(1+R)*n^(-r) := by
    have hz := ha.low_le hx (one_le_rpow hn ha.2.1.le)
    rw [sqrt_one,one_div] at hz
    refine (mul_le_mul h.1 hψ.2.1 (norm_nonneg _) (by positivity)).trans ?_
    rw [div_eq_mul_inv,mul_right_comm]
    exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hL hc,
      mul_le_mul_of_nonneg_left hL (mul_nonneg hc hr)]) hz (by positivity) (by
        have := zero_lt_one.trans_le hL;positivity)
  have hz : 0 ≤ ∑' j, dyad j^(-residual s p P) :=
    tsum_nonneg fun i => rpow_nonneg (zero_le_one.trans (dyad_ge i)) _
  have h₁ := mul_le_mul_of_nonneg_right (levels_le hb hx hL)
    (by positivity : 0 ≤ C*(9*M+2)*(1+R)*n^(-r))
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ log n*(1+R) from
    one_le_mul_of_one_le_of_one_le hL (by linarith))
    (mul_nonneg (by positivity : 0 ≤ C*(9*M+1)*n^(-r)) hz)
  unfold lossConstant
  linarith only [hm₀,h₁,h₂]

end NonparametricBayes.BesovSeries

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.WeakEnergy

/-! # A fixed multiple of the log-balanced squared rate
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. On the simultaneous good event
all squared costs fit at a single fixed multiple. This implies
the assertion for every multiplier tending to infinity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

variable {n : ℕ} {β C p D d E : ℝ} {g f : ℕ → ℝ}

def sharpFactor (β C p D E : ℝ) :=
  2*sharpConstant C p D + 2*(stretch (slack β)+1)^2*E + 2*(1+1/(2*β))

theorem sobWindow_le (hn : 0 < n) (hl : 1 ≤ log n)
    (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hu : (sobWindow β (d*p) n:ℝ) ≤ 2*logDimension β (d*p) n) (hb : 0 < β) :
    sobWindow β (d*p) n * (sharpRadius C p D d n / √(n:ℝ))^2 ≤
      2*sharpConstant C p D * sharpRate β (d*p) n := by
  have hL : 0 < log n := by linarith
  have he : sharpRadius C p D d n ^ 2 = sharpConstant C p D * (log n)^(d*p) :=
    sq_sqrt (by unfold sharpConstant;positivity)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
  rw [div_pow,sq_sqrt (by positivity),he,← logDimension_eq_sharpRate hb hn hL]
  ring

theorem outside_cost_le {f g K v : ℝ} (_hv : 0 ≤ v) (_hk : 0 ≤ K) (hf : |f| ≤ K*|g|+v) :
    ENNReal.ofReal ((f-g)^2) ≤ ENNReal.ofReal (2*(K+1)^2)*ENNReal.ofReal (g^2) +
      2*ENNReal.ofReal (v^2) := by
  have he : |f-g| ≤ (K+1)*|g|+v := by linarith [abs_sub f g]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  have hh : ((K+1)*|g|)^2 = (K+1)^2*g^2 := by rw [mul_pow,sq_abs]
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((K+1)*|g|-v)])

theorem sharp_split_le (hb : 0 < β) (hn : 0 < n) (hf : f ∉ badPair β C p D d n g) :
    let J := sobWindow β (d*p) n
    let F := Finset.range J
    sequenceLoss g f ≤ ENNReal.ofReal (J*(sharpRadius C p D d n/√(n:ℝ))^2) +
      ENNReal.ofReal (2*(stretch (slack β)+1)^2)*highEnergy F g +
      2*highEnergy F (tolerance β n) := by
  intro J F
  have hp : 0 < √(n:ℝ) := by positivity
  rw [← paid_prefix_eq,highEnergy,highEnergy,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
    ← tsum_add,← tsum_add]
  refine tsum_le_tsum fun i => ?_
  by_cases hi : i < J
  · have he : |√(n:ℝ)*(f i-g i)| ≤ sharpRadius C p D d n := le_of_not_gt fun he =>
      hf (.inl ⟨i,Finset.mem_range.mpr hi,he⟩)
    rw [abs_mul,abs_of_pos hp] at he
    rw [ite_eq_left hi]
    refine le_trans (le_trans ?_ le_self_add) le_self_add
    have hx := pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀ hp).mpr
      ((mul_comm _ _).le.trans he)) 2
    rw [sq_abs] at hx
    exact ENNReal.ofReal_le_ofReal hx
  have he : |f i| ≤ stretch (slack β)*|g i|+tolerance β n i := le_of_not_gt fun he =>
    hf (.inr ⟨i,le_of_not_gt hi,he⟩)
  have hh : i ∉ F := mt Finset.mem_range.mp hi
  rw [ite_eq_right hi,ite_eq_right hh,ite_eq_right hh,zero_add]
  have hc := slack_pos hb
  exact outside_cost_le (tolerance_pos _ _ _).le (by unfold stretch;positivity) he

theorem sharp_loss_le (hb : 0 < β) (hc : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ E)
    (hg : (∑' i, ENNReal.ofReal (frequencyWeight β i*(g i)^2)) ≤ ENNReal.ofReal E)
    (hn : 0 < n) (hl : 1 ≤ log n) (hp : 0 < d*p) (hx : 1 ≤ logDimension β (d*p) n)
    (hu : (sobWindow β (d*p) n:ℝ) ≤ 2*logDimension β (d*p) n)
    (hf : f ∉ badPair β C p D d n g) :
    sequenceLoss g f ≤ ENNReal.ofReal (sharpFactor β C p D E * sharpRate β (d*p) n) := by
  have h := ENNReal.ofReal_le_ofReal (sobWindow_le (p := p) hn hl hc hD hu hb)
  have hr : 0 < sharpRate β (d*p) n := by
    rw [sharpRate_eq hn (by linarith)]
    exact rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  refine (sharp_split_le hb hn hf).trans ?_
  refine (add_le_add (add_le_add h (mul_le_mul' le_rfl
    (weak_truth_energy_le hb hn (by linarith) hx hg))) (mul_le_mul' le_rfl
      (weak_tolerance_energy_le hb hp hn hl hx))).trans_eq ?_
  have hk : 0 ≤ sharpConstant C p D := by unfold sharpConstant;positivity
  rw [← ENNReal.ofReal_ofNat]
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ sharpRate β (d*p) n)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold sharpFactor
  congr 1
  ring

end NonparametricBayes.HeavyTailedSeries

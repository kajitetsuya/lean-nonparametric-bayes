/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BlockObstruction
public import NonparametricBayes.Semiparametric.SlowSampling

/-! # Necessary smoothness for functional calibration
GV (2017), Theorem 12.17(iv), pp. 386–387. An eventual lower bound on coefficient magnitudes is enough. The slowly varying function is measurable and positive on the positive half-line.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

theorem le_rough {x C D y z q : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hy : 0 < y) (h₁ : y⁻¹ ≤ C*x^(-q/2)) (h₂ : D*x^(-q-1/2)*y ≤ |z|) :
    x^(-q) ≤ (C/D)^2*x*z^2 := by
  have hu : D*x^(-q-1/2) ≤ |z| * (C*x^(-q/2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    rw [← div_eq_mul_inv,le_div_iff₀ hy]
    exact h₂
  have he : x^(-q/2) * x^(-q/2-1/2) = x^(-q-1/2) := by
    rw [← rpow_add hx]
    congr 1
    ring
  have ha : x^(-q/2-1/2) ≤ C/D * |z| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hD]
    apply le_of_mul_le_mul_left _ (show 0 < x^(-q/2) by positivity)
    rw [← mul_assoc,he]
    exact (mul_comm _ _).trans_le (hu.trans_eq (by ring))
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) hx.le
  rw [mul_pow,sq_abs,← rpow_mul_natCast hx.le,← rpow_add_one hx.ne'] at hh
  rw [show (-q/2-1/2)*(↑(2:ℕ):ℝ)+1 = -q by push_cast;ring] at hh
  exact hh.trans_eq (by ring)

variable {c t : ℕ → ℝ} {q r D : ℝ} {S : ℝ → ℝ}

theorem necessary_smoothness (hr : 0 < r) (hc : compatible c (powerPrior r))
    (hm : Measurable S) (hs : slowReal S) (hp : ∀ x, 0 < x → 0 < S x) (hD : 0 < D)
    (hl : ∀ᶠ i : ℕ in atTop, D*((i:ℝ)+1)^(-q-1/2)*S (i+1) ≤ |c i|)
    (ht : Tendsto (fun n => gap c (powerPrior r) (noise n) t) atTop (𝓝 0)) :
    0 ≤ q ∧ slow (effective c (powerPrior r)) := by
  have hn : c ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hl.exists
    rw [h,Pi.zero_apply,abs_zero] at hi
    exact (not_lt_of_ge hi) (mul_pos (by positivity) (hp _ (by positivity)))
  refine ⟨?_,(stable_variance (power_pos r) hc hn ht).slowly⟩
  by_contra! h
  obtain ⟨C,hC,hb⟩ := exists_sampled_subpower hm hs hp (show 0 < -q/2 by linarith)
  refine polynomial_obstruction hr hc (neg_pos.mpr h) (show 0 < (C/D)^2 by positivity) ?_ ht
  filter_upwards [hl] with i hi
  have hu := hb (i+1) (by omega)
  push_cast at hu
  exact le_rough (by positivity) hD (hp _ (by positivity)) hu hi

end NonparametricBayes.WhiteNoise

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FractionalFloor
public import NonparametricBayes.Fractional.FractionalSequence
public import NonparametricBayes.Series.TransitionBand

/-! # A saturated truth at the predicted transition
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 2, PDF p. 7. The same truth works for all observation
sample sizes and all posterior powers. The calibration itself
allows p up to two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
variable {α β p c k n x : ℝ}

def saturated (β c : ℝ) (i : ℕ) := c*powerScale β (freq i)

theorem hyper_saturated {L : ℝ} (β : ℝ) (hc : 0 < c) (hl : c ≤ L) :
    Hyper (saturated β c) β L := by
  intro i
  have ht := zero_lt_one.trans_le (freq_ge i)
  rw [saturated,abs_of_pos (by unfold powerScale;positivity)]
  exact mul_le_mul_of_nonneg_right hl (by unfold powerScale;positivity)

theorem complexity_le (hp : p ≤ 2) (ha : β ≤ α) :
    complexity α β p ≤ α := by
  unfold complexity
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ha)]

theorem band_parameters (hb : 0 < β) (ha : β < α) (hp : 0 < p) (hu : p ≤ 2)
    {n : ℕ} (hn : 0 < n) (i) (hi : i ∈ bandIndex (complexity α β p) n) :
    let x := dimension α β p n
    1 ≤ x ∧ x ≤ freq i ∧ freq i ≤ 4*x ∧
    |√(n:ℝ)*powerScale α (freq i)| ≤ 1 ∧
    ((√(n:ℝ))*powerScale β (freq i))^2 ≤ x^(p*(α-β)) := by
  intro x
  have hc := dim_pos hb ha.le hp
  have hl : 1 ≤ x := (effective_bounds hc (le_refl 0)
    (by exact_mod_cast show 1 ≤ n from hn : 1 ≤ (n:ℝ))).1
  have hx := zero_lt_one.trans_le hl
  have hk := zero_lt_one.trans_le (freq_ge i)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  have hs : x ≤ freq i := effective_le_freq h₁
  have ht : freq i ≤ 4*x := by
    have h : freq i ≤ 2*(cutoff (complexity α β p) 0 n:ℝ) := by
      unfold freq
      exact_mod_cast (show i+1 ≤ 2*cutoff (complexity α β p) 0 n from h₂)
    unfold x dimension
    linarith [(cutoff_bounds hc (le_refl 0) hn).2.2.2]
  refine ⟨hl,hs,ht,?_,?_⟩
  · rw [abs_of_pos (by unfold powerScale;positivity)]
    exact (mul_le_mul_of_nonneg_left (power_mono (freq_ge _) (complexity_le hu ha.le))
      (sqrt_nonneg _)).trans (band_scale hc hn i hi).2
  have he : √(n:ℝ) = x^(1/2+complexity α β p) := by
    simpa [x,dimension]
        using (effective_rpow_eq_sqrt hc (le_refl 0) (by positivity : 0 < (n:ℝ))).symm
  rw [he,powerScale]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hs
      (by linarith : -(1/2+β) ≤ 0)) (by positivity)) 2).trans_eq ?_
  rw [← rpow_add hx,← rpow_mul_natCast hx.le]
  unfold complexity
  congr 1
  push_cast
  ring

theorem rpow_le_powerScale (ha : β < α) (hp : 0 < p) (hu : p ≤ 1)
    (hc : 0 < c) (hl : c ≤ 1/64) (hx : 1 ≤ x) (hk : x ≤ k) :
    c/4 * x^(p*(α-β)) ≤
      (c*powerScale β k/2 / powerScale α k)^p / (2*p) := by
  have hx' := zero_lt_one.trans_le hx
  have hk' := hx'.trans_le hk
  have he : c*powerScale β k/2 / powerScale α k = c/2 * k^(α-β) := by
    rw [powerScale,powerScale,show α-β = -(1/2+β) - -(1/2+α) by ring,rpow_sub hk']
    ring
  rw [he,mul_rpow (by positivity) (by positivity),← rpow_mul hk'.le,mul_comm (α-β),
    le_div_iff₀ (by positivity)]
  have h₁ : c/2 ≤ (c/2)^p := by
    simpa using rpow_le_rpow_of_exponent_ge (by positivity : 0 < c/2) (by linarith) hu
  have h₂ := rpow_le_rpow hx'.le hk (mul_nonneg hp.le (sub_nonneg.mpr ha.le))
  rw [mul_right_comm]
  exact mul_le_mul (le_trans (by nlinarith) h₁) h₂ (by positivity) (by positivity)

end NonparametricBayes.TemperedPosterior

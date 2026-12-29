/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovPowers

/-! # Level bounds for coarse, intermediate, and sparse signals
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11 and Appendix D, pp. 32–36. The high
frequency bound holds relative to the actual truth at every
coefficient. It does not require all high signals below noise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ψ : Option Wave → E} {s p P M C R n a b r : ℝ} {g f : Coeff}

def Profile (s n a b R : ℝ) (g f : Coeff) :=
  |f none-g none| ≤ R/√n ∧
  (∀ l, dyad l ≤ n^b → ∀ i, |block (f-g) l i| ≤ R/√n) ∧
  ∀ l, n^a < dyad l → ∀ i, |block f l i| ≤ 8*|block g l i| + dyad l^(-(s+1))

theorem Profile.blockBound_block (h : Profile s n a b R g f) (hg : Envelope s p M g)
    (hp : 1 ≤ p) {l : ℕ} (hl : n^a < dyad l) :
    BlockBound p (block (f-g) l) ((9*M+1)*dyad l^(-decay s p)) := by
  refine BesovSeries.blockBound_block hg hp (by norm_num : (0:ℝ) ≤ 9) fun i => ?_
  change |block f l i - block g l i| ≤ _
  exact (abs_sub _ _).trans (by linarith [h.2.2 l hl i])

theorem Profile.head_le (h : Profile s n a b R g f) (hg : Envelope s p M g)
    (hp : 1 ≤ p) (hl : p ≤ P) (hψ : Synthesis ψ P C) (hn : 0 < n) (hr : 0 ≤ R)
    (ha : Balanced s p P r a b) {l : ℕ} (hu : l < firstAbove (n^b)) :
    ‖level ψ (f-g) l‖ ≤ C*(9*M+2)*(1+R)*n^(-r) := by
  have hc := hψ.1
  have hm := hg.1
  have hP : 0 < P := by linarith
  have hv := h.2.1 l (dyad_le hu)
  by_cases hk : dyad l ≤ n^a
  · refine (hψ.norm_level_le_sqrt_dyad hP l (by positivity) hv).trans ?_
    calc
      _ = C*R*(√(dyad l)/√n) := by ring
      _ ≤ C*R*n^(-r) := mul_le_mul_of_nonneg_left (ha.low_le hn hk) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc C (9*M+2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hc) (by positivity)
  refine (hψ.middle_le (by linarith : 0 < p) hl (by positivity)
    (h.blockBound_block hg hp (lt_of_not_ge hk)) (by positivity) hv).trans ?_
  have hx : p/P ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hP).mpr hl⟩
  have h₁ := power_le (show 0 ≤ 9*M+1 by positivity) hx.1 hx.2
  have h₂ := power_le hr (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)
  have hk' := zero_lt_one.trans_le (dyad_ge l)
  have h₃ := ha.middle_le hn hP (le_of_not_ge hk) (dyad_le hu)
  rw [div_eq_mul_inv R,mul_rpow hr (by positivity)]
  refine le_trans ?_ (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (h₁.trans_eq (by ring : 1+(9*M+1) = 9*M+2)) hc) h₂ (by positivity) (by positivity))
    h₃ (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem Profile.tail_le (h : Profile s n a b R g f) (hg : Envelope s p M g)
    (hp : 1 ≤ p) (hl : p ≤ P) (hψ : Synthesis ψ P C) (hn : 1 ≤ n)
    (ha : Balanced s p P r a b) (he : 0 < residual s p P) (j : ℕ) :
    ‖level ψ (f-g) (j+firstAbove (n^b))‖ ≤ C*(9*M+1)*n^(-r)*dyad j^(-residual s p P) := by
  have hc := hψ.1
  have hm := hg.1
  have hx : n^a < dyad (j+firstAbove (n^b)) :=
    lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn ha.2.2.1)
      ((lt_dyad _).trans_le (dyad_mono (Nat.le_add_left _ _)))
  refine (hψ.norm_level_le_dyad_rpow (by linarith : 0 < p) hl (by positivity)
      (h.blockBound_block hg hp hx)).trans ?_
  rw [mul_assoc (C*(9*M+1)),mul_comm (n^(-r))]
  exact mul_le_mul_of_nonneg_left (ha.high_le (zero_lt_one.trans_le hn) he j) (by positivity)

end NonparametricBayes.BesovSeries

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PriorExponential

/-! # Multiplicative error from a small perturbation
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. A pointwise bound and its conditional mean.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

/-- The envelope controls the relative error, so its mean only needs to
be multiplied by a bootstrap transform. -/
def multiplier (s M y : ℝ) := (s*(1+M)*exp (s*M))*exp ((s+1)*y)

theorem abs_le_multiplier {a b s M y : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hy : 0 ≤ y) (hd : |a-b| ≤ s*(y+M)) :
    |exp a - exp b| ≤ multiplier s M y * exp b := by
  have hp := mul_nonneg hs (add_nonneg hy hM)
  have he : exp (s*(y+M))-1 ≤ s*(y+M)*exp (s*(y+M)) := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-(s*(y+M)))) (exp_pos (s*(y+M))).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    linarith
  have hk : y+M ≤ (1+M)*exp y := by
    nlinarith [add_one_le_exp y,mul_nonneg hM hy]
  have hm : s*(y+M)*exp (s*(y+M)) ≤ multiplier s M y := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hs)
      (exp_pos _).le).trans_eq ?_
    unfold multiplier
    rw [show (s+1)*y = y+s*y by ring,exp_add y]
    rw [show s*(y+M) = s*M+s*y by ring,exp_add]
    ring
  have hv := exp_le_exp.mpr (abs_le.mp hd).2
  have hw := exp_le_exp.mpr (show b-a ≤ s*(y+M) by linarith [(abs_le.mp hd).1])
  rw [exp_sub,div_le_iff₀ (exp_pos b)] at hv
  rw [exp_sub,div_le_iff₀ (exp_pos a)] at hw
  rw [abs_sub_le_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (he.trans hm) (exp_pos b).le]
  rcases le_total a b with hab|hab
  · have hh : 0 ≤ multiplier s M y := by unfold multiplier;positivity
    nlinarith [mul_le_mul_of_nonneg_right (he.trans hm) (exp_pos a).le,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hab) hh]
  have hh : 0 ≤ multiplier s M y := by unfold multiplier;positivity
  exact (sub_nonpos.mpr (exp_le_exp.mpr hab)).trans (mul_nonneg hh (exp_pos _).le)

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ}
    {C c M s : ℝ}

theorem integrable_multiplier_and_integral_multiplier_le (h : IsDirichletProcess α D)
    (ht : EnvelopeTail α G C c)
    (hm : Measurable G) (hp : ∀ x, 0 ≤ G x) (hs : 0 ≤ s) (hM : 0 ≤ M) :
    Integrable (fun p => multiplier s M (atMeasure G p)) D ∧
    (∫ p, multiplier s M (atMeasure G p) ∂D) ≤
      s*(1+M)*(C/α.real univ)*exp (c*(s+1)^2+s*M) := by
  obtain ⟨hi,he⟩ := prior_exp h ht hm hp (show 0 < s+1 by positivity)
  unfold multiplier
  rw [integral_const_mul,exp_add]
  exact ⟨hi.const_mul _, (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ s*(1+M)*exp (s*M))).trans_eq (by ring)⟩

end NonparametricBayes.LaplaceTransform

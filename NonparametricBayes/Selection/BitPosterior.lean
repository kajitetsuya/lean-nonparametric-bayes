/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitSecondMoment

/-! # A uniform lower bound on posterior mass away from the truth
GV (2017), Theorem 10.3, p. 274. Bayes disintegration and
a bounded second moment suffice. No explicit formula for a
posterior version is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.BitModel

attribute [local instance] isProbabilityMeasure_prior isMarkovKernel_observations

theorem hit_split_le {s r : ℝ≥0∞} (hs : s ≠ ∞) (hr : r ≤ 1) :
    s*r ≤ r + ENNReal.ofReal (1/4)*s^2 := by
  have ht := hr.trans_lt ENNReal.one_lt_top
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top hr
  rw [ENNReal.toReal_one] at hb
  have hh : s.toReal*r.toReal ≤ r.toReal + 1/4*s.toReal^2 := by
    nlinarith [sq_nonneg (s.toReal-2*r.toReal),ENNReal.toReal_nonneg (a := r)]
  have he := ENNReal.ofReal_le_ofReal hh
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hs,
    ENNReal.ofReal_toReal ht.ne] at he

theorem hits_weighted_le (n : ℕ) {g : (Fin n → Point) → ℝ≥0∞}
    (hm : Measurable g) (hb : ∀ x, g x ≤ 1) :
    (∫⁻ x, hits n x*g x ∂sampleLaw base n) ≤
      (∫⁻ x, g x ∂sampleLaw base n) + ENNReal.ofReal (1/2) := by
  refine (lintegral_mono (fun x => hit_split_le (hits_ne_top n x) (hb x))).trans ?_
  rw [lintegral_add_left hm,lintegral_const_mul _ ((measurable_hits n).pow_const 2)]
  refine add_le_add le_rfl ((mul_le_mul' le_rfl (hits_second_le n)).trans_eq ?_)
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
  norm_num

theorem le_posterior {n : ℕ} {R : Kernel (Fin n → Point) ℕ} [IsMarkovKernel R]
    (h : IsPosterior (prior n) (observations n) R) :
    ENNReal.ofReal (1/4) ≤ ∫⁻ x, R x ({0} : Set ℕ)ᶜ ∂sampleLaw base n := by
  let A := ({0} : Set ℕ)ᶜ
  let g := fun x => R x A
  let r := ∫⁻ x, g x ∂sampleLaw base n
  have hm : Measurable g := R.measurable_coe (measurableSet_singleton _).compl
  have hb (x) : g x ≤ 1 := prob_le_one
  have ht : r ≤ 1 := (lintegral_mono hb).trans_eq (by simp)
  have he := h.integrate_eq (measurableSet_singleton 0).compl
    (measurable_const (a := (1:ℝ≥0∞)))
  simp only [mul_one,lintegral_one,measure_univ,Measure.restrict_apply_univ,prior_alternatives_eq]
      at he
  change (∫⁻ x, g x ∂(observations n ∘ₘ prior n)) = ENNReal.ofReal (1/2) at he
  rw [predictive_integral_eq n hm] at he
  have hu : ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (1/2)*(r+(r+ENNReal.ofReal (1/2))) :=
    he.symm.trans_le (mul_le_mul' le_rfl (add_le_add le_rfl (hits_weighted_le n hm hb)))
  have hr := (ht.trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_toReal hr,← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at hu
  change ENNReal.ofReal (1/4) ≤ r
  exact (ENNReal.ofReal_le_ofReal (by linarith : 1/4 ≤ r.toReal)).trans ENNReal.ofReal_toReal_le

end NonparametricBayes.BitModel

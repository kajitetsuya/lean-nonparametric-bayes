/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.DampedCoordinate

/-! # Small-ball probabilities from a block of comparable scales
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. Only the truth energy on the chosen
finite block enters. The loss on sequence space can be infinite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] observe_markov reverse_markov scale_probability productPrior_prob
  data_markov product_markov direct_markov direct_update_markov

variable {I : Type*} [Countable I] {s g : I → ℝ} {b t u : ℝ}

theorem block_laplace (H : Measure ℝ) [IsProbabilityMeasure H]
    (B : Finset I) (hb : 0 < b) (hs : ∀ i ∈ B, b ≤ t*s i ∧ t*s i ≤ 1)
    (hu : 0 ≤ u) (g : I → ℝ) :
    (∫⁻ y, productUpdate (productPrior H s) (fun _ => t) y
      {f | sequenceLoss g f ≤ ENNReal.ofReal u} ∂dataLaw (fun _ => t) g) ≤
    ENNReal.ofReal (exp (t^2*u+(gain H b).toReal*(t^2*(∑ i ∈ B, (g i)^2)-B.card))) := by
  let D := ENNReal.ofReal (exp (-(t^2*u)))
  have hd : D ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  apply (ENNReal.mul_le_mul_iff_right hd ENNReal.ofReal_ne_top).mp
  unfold D
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun _ => small_block B t g _ hu).trans ?_
  rw [block_observable _ _ _ (fun i => damp t (g i)) (fun _ => damp_measurable _ _)]
  have he := Finset.prod_le_prod (s := B)
    (f := fun i => dampRisk H (s i) t (g i))
    (g := fun i => ENNReal.ofReal (exp ((gain H b).toReal*((t*g i)^2-1))))
    (fun i hi => damp_mgf H hb (hs i hi).1 (hs i hi).2 (g i))
  refine he.trans_eq ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp only [mul_pow,← Finset.mul_sum]
  congr 2
  ring

theorem block_decay (H : Measure ℝ) [IsProbabilityMeasure H] (B : Finset I) (hb : 0 < b)
    (hs : ∀ i ∈ B, b ≤ t*s i ∧ t*s i ≤ 1)
    (hg : t^2*(∑ i ∈ B, (g i)^2) ≤ B.card/2)
    (hu : 0 ≤ u) (hr : t^2*u ≤ (gain H b).toReal*B.card/4) :
    (∫⁻ y, productUpdate (productPrior H s) (fun _ => t) y
      {f | sequenceLoss g f ≤ ENNReal.ofReal u} ∂dataLaw (fun _ => t) g) ≤
        ENNReal.ofReal (exp (-((gain H b).toReal*B.card/4))) := by
  refine (block_laplace H B hb hs hu g).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  linarith [mul_le_mul_of_nonneg_left hg (ENNReal.toReal_nonneg (a := gain H b))]

end NonparametricBayes.HeavyTailedSeries

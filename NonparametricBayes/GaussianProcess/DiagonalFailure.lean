/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.AveragedGaussian
public import NonparametricBayes.GaussianProcess.EndpointScale

/-! # Expected posterior tails for the two diagonal experiments
Rosa, arXiv:2512.20503v1, Theorem 1, p. 6. Both failures are obtained at the same
fixed zero truth. The weight on the coordinate and the conditional
noise variance are distinguished throughout.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis EmpiricalGram
attribute [local instance] design_probability sample_probability grouped_markov noises_markov mixture_markov

def totalLoss (w : ℕ → ℝ) (u : Values) := ∑' j, ENNReal.ofReal (w j * u j^2)
def miss (n : ℕ) (w : ℕ → ℝ) :=
  {u : Values | ENNReal.ofReal ((slow n*critical n)^2) < totalLoss w u}

theorem miss_measurable (n : ℕ) (w : ℕ → ℝ) : MeasurableSet (miss n w) := by
  refine measurableSet_lt measurable_const ?_
  unfold totalLoss
  exact Measurable.tsum fun i => by fun_prop

theorem block_below {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (m : ℕ) (u : Values) :
    ENNReal.ofReal (blockLoss m w u) ≤ totalLoss w u := by
  rw [blockLoss,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw _).le (sq_nonneg _))]
  let f := fun j => ENNReal.ofReal (w j*u j^2)
  have hi : Function.Injective (block m) := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  refine le_trans ?_ (sum_le_tsum (f := f) (Finset.univ.image (block m)))
  rw [Finset.sum_image hi.injOn]

theorem posterior_tail (V : ℝ) (w r : ℕ → ℝ) (n : ℕ) :
    (∫⁻ z, grouped n V z (miss n w) ∂(sample design n ⊗ₘ noises n r)) =
      (sample design n ⊗ₘ mixture n V r) {z | z.2 ∈ miss n w} := by
  have ha := miss_measurable n w
  rw [Measure.lintegral_compProd ((grouped n V).measurable_coe ha),
    Measure.compProd_apply (show MeasurableSet {z : Draw n × Values | z.2 ∈ miss n w} from measurable_snd ha)]
  apply lintegral_congr
  intro x
  change _ = mixture n V r x (miss n w)
  rw [mixture,Kernel.comp_apply' _ _ _ ha,Kernel.prod_apply,Kernel.id_apply,
    lintegral_prod _ ((grouped n V).measurable_coe ha).aemeasurable,lintegral_dirac]

theorem diagonal_failure {V : ℝ} (hv : 0 < V) {w r : ℕ → ℝ}
    (hw : ∀ j, 0 < w j) (hr : ∀ j, 0 ≤ r j)
    (hp : ∀ j, mass j*log (scale j) ≤ w j*r j) :
    ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (3/64) ≤
      ∫⁻ z, grouped (m^4) V z (miss (m^4) w) ∂(sample design (m^4) ⊗ₘ noises (m^4) r) := by
  filter_upwards [below_floor hv,eventually_ge_atTop 400] with m he hm
  have ht := block_failure hm hv (actual_mixture hv hr) hw hr
    (fun i => (middle_product (by omega) i).1.trans (hp _))
  rw [posterior_tail]
  refine ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ht).trans (measure_mono ?_)
  intro z hz
  have hx := lt_of_le_of_lt he (show priceFloor m V < blockLoss m w z.2 from hz)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sq_nonneg _) hx)).mpr hx)
    (block_below hw m z.2)

end NonparametricBayes.RidgeRegression

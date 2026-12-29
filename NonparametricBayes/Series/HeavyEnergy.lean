/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.FrequencyRisk

/-! # Product support and the transfer of posterior versions
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10. A finite p-moment with
1 ≤ p ≤ 2 and a p-summable scale sequence suffice for finite
energy at every fixed sample size under bounded sensitivities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_dataLaw isMarkovKernel_productUpdate

variable {I : Type*} [Countable I] {p q : ℝ}

/-- The sum of the `p`-th powers of the absolute coefficients. -/
def seriesPower (p : ℝ) (f : I → ℝ) := ∑' i, ENNReal.ofReal (|f i|^p)

theorem scale_moment_eq (H : Measure ℝ) (s : ℝ) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (|x|^p) ∂scaleLaw H s) =
      ENNReal.ofReal (|s|^p) * moment H p := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (|x|^p)) :=
    ((continuous_abs.rpow_const fun _ => Or.inr hp).measurable).ennreal_ofReal
  rw [scaleLaw,lintegral_map hm (by fun_prop),moment,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => by rw [abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul (by positivity)]

theorem moment_ne_top {H : Measure ℝ} [IsProbabilityMeasure H]
    (hp : 0 ≤ p) (hq : p ≤ q) (h : moment H q ≠ ∞) : moment H p ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h⟩) ?_
  unfold moment
  rw [← show (∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂H) = 1 by simp,← lintegral_add_left measurable_const]
  refine lintegral_mono fun x => ?_
  rcases le_total |x| 1 with he|he
  · exact (ENNReal.ofReal_le_one.mpr (rpow_le_one (abs_nonneg _) he hp)).trans le_self_add
  exact (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le he hq)).trans le_add_self

omit [Countable I] in
theorem energy_ne_top {f t : I → ℝ} (hp : 1 ≤ p) (hu : p ≤ 2)
    (hf : seriesPower p f ≠ ∞) {B : ℝ} (ht : ∀ i, |t i| ≤ B) :
    energy t f ≠ ∞ := by
  let A := (seriesPower p f).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  let C := B^2*(1+A)
  have hc : 0 ≤ C := by unfold C;positivity
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show ENNReal.ofReal C ≠ ∞ from ENNReal.ofReal_ne_top) hf) ?_
  unfold seriesPower
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have hx : |f i|^p ≤ A := by
    have he := ENNReal.toReal_mono hf (le_tsum (f := fun i => ENNReal.ofReal (|f i|^p)) i)
    rwa [ENNReal.toReal_ofReal (by positivity)] at he
  have hb : (f i)^2 ≤ (1+A)*|f i|^p := by
    rcases le_total |f i| 1 with h|h
    · have he := rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h (by linarith : 0 ≤ p) hu
      rw [rpow_two,sq_abs] at he
      exact he.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have he := rpow_le_rpow_of_exponent_le h hp
    rw [rpow_one] at he
    rw [← sq_abs,sq]
    exact mul_le_mul (by linarith) he (abs_nonneg _) (by positivity)
  rw [← ENNReal.ofReal_mul hc,mul_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
  rw [sq_abs] at he
  unfold C
  rw [mul_assoc]
  exact mul_le_mul he hb (sq_nonneg _) (sq_nonneg _)

theorem prior_power_eq (H : Measure ℝ) [IsProbabilityMeasure H] (s : I → ℝ) (hp : 0 ≤ p) :
    (∫⁻ f, seriesPower p f ∂Measure.infinitePi (productPrior H s)) = seriesPower p s * moment H p := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (|x|^p)) :=
    ((continuous_abs.rpow_const fun _ => Or.inr hp).measurable).ennreal_ofReal
  unfold seriesPower
  rw [lintegral_tsum (f := fun i (f : I → ℝ) => ENNReal.ofReal (|f i|^p))
    (fun i => (hm.comp (measurable_pi_apply i)).aemeasurable),← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  exact ((measurePreserving_eval_infinitePi (productPrior H s) i).lintegral_comp hm).trans
    (scale_moment_eq H _ hp)

theorem ae_energy_ne_top {H : Measure ℝ} [IsProbabilityMeasure H] {s t : I → ℝ}
    (hp : 1 ≤ p) (hu : p ≤ 2) (hs : seriesPower p s ≠ ∞) (hH : moment H p ≠ ∞)
    {B : ℝ} (ht : ∀ i, |t i| ≤ B) :
    ∀ᵐ f ∂Measure.infinitePi (productPrior H s), energy t f ≠ ∞ := by
  have hm : Measurable (seriesPower (I := I) p) := Measurable.tsum fun i => by fun_prop
  have he := ae_lt_top hm (μ := Measure.infinitePi (productPrior H s))
    (by rw [prior_power_eq H s (by linarith : 0 ≤ p)];exact ENNReal.mul_ne_top hs hH)
  exact he.mono fun _ h => energy_ne_top hp hu h.ne ht

end NonparametricBayes.HeavyTailedSeries

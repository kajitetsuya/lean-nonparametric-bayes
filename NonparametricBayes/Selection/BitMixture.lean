/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitSample
public import NonparametricBayes.Contraction.Disintegration
public import NonparametricBayes.Contraction.StarExperiment

/-! # The finite hierarchical mixture on bit alternatives
GV (2017), Theorem 10.3, pp. 272–274. At sample size n,
half the prior mass is at the truth. The remaining half is
shared equally by the first two to the power n alternatives.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
namespace NonparametricBayes.BitModel

attribute [local instance] isMarkovKernel_observations

def columns (n : ℕ) := range (2^n)

def prior (n : ℕ) : Measure ℕ :=
  ENNReal.ofReal (1/2) • (Measure.dirac 0 +
    ((2:ℝ≥0∞)^n)⁻¹ • ∑ i ∈ columns n, Measure.dirac (i+1))

theorem prior_eval_eq (n : ℕ) (g : ℕ → ℝ≥0∞) :
    (∫⁻ i, g i ∂prior n) =
      ENNReal.ofReal (1/2)*(g 0+((2:ℝ≥0∞)^n)⁻¹ * ∑ i ∈ columns n, g (i+1)) := by
  rw [prior,lintegral_smul_measure,lintegral_add_measure,lintegral_smul_measure,
    lintegral_finsetSum_measure]
  simp only [lintegral_dirac,smul_eq_mul]

theorem columns_sum (n : ℕ) :
    ((2:ℝ≥0∞)^n)⁻¹ * (∑ _i ∈ columns n, (1:ℝ≥0∞)) = 1 := by
  rw [columns,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness)]

theorem isProbabilityMeasure_prior (n : ℕ) : IsProbabilityMeasure (prior n) := by
  constructor
  have he := prior_eval_eq n (fun _ => 1)
  rw [lintegral_one,columns_sum,mul_add,mul_one,TwoMetricCounterexample.half_add_half_eq_one] at he
  exact he

attribute [local instance] isProbabilityMeasure_prior

theorem measure_prior_singleton_eq (n : ℕ) : prior n {0} = ENNReal.ofReal (1/2) := by
  have he := prior_eval_eq n (({0} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞))
  rw [lintegral_indicator_one (measurableSet_singleton _)] at he
  simpa using he

theorem prior_alternatives_eq (n : ℕ) : prior n ({0} : Set ℕ)ᶜ = ENNReal.ofReal (1/2) := by
  rw [prob_compl_eq_one_sub (measurableSet_singleton _),measure_prior_singleton_eq,
    ← TwoMetricCounterexample.half_add_half_eq_one,ENNReal.add_sub_cancel_right
      ENNReal.ofReal_ne_top]

def hits (n : ℕ) (x : Fin n → Point) :=
  ∑ i ∈ columns n, (hit n i).indicator (1 : (Fin n → Point) → ℝ≥0∞) x

theorem measurable_hits (n : ℕ) : Measurable (hits n) :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurableSet_hit n i)

theorem hits_ne_top (n : ℕ) (x : Fin n → Point) : hits n x ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun i _ => by
    by_cases h : x ∈ hit n i <;> simp [h]

theorem predictive_integral_eq (n : ℕ) {g : (Fin n → Point) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂(observations n ∘ₘ prior n)) =
      ENNReal.ofReal (1/2) * ((∫⁻ x, g x ∂sampleLaw base n) +
        ∫⁻ x, hits n x * g x ∂sampleLaw base n) := by
  rw [Measure.lintegral_bind (observations n).aemeasurable hg.aemeasurable,prior_eval_eq,
    observations_zero]
  have he (i : ℕ) : ((2:ℝ≥0∞)^n)⁻¹ * (∫⁻ x, g x ∂observations n (i+1)) =
      ∫⁻ x, (hit n i).indicator (1 : (Fin n → Point) → ℝ≥0∞) x * g x ∂sampleLaw base n := by
    rw [observations_succ,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]
    rw [← lintegral_indicator (measurableSet_hit n i)]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ hit n i <;> simp [h]
  rw [Finset.mul_sum]
  simp_rw [he,hits,Finset.sum_mul]
  rw [lintegral_finsetSum (f := fun i x => (hit n i).indicator
    (1 : (Fin n → Point) → ℝ≥0∞) x * g x) _ (fun i _ =>
    (measurable_const.indicator (measurableSet_hit n i)).mul hg)]

theorem posterior_exists (n : ℕ) :
    ∃ R : Kernel (Fin n → Point) ℕ, ∃ _ : IsMarkovKernel R,
      IsPosterior (prior n) (observations n) R :=
  ⟨posterior _ _,inferInstance,isPosterior_canonical⟩

end NonparametricBayes.BitModel

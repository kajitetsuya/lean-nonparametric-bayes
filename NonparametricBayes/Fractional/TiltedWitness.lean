/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.LogWeightEvidence
public import NonparametricBayes.Contraction.ProductMoments
public import NonparametricBayes.Testing.IID

/-! # Witness for a product of unnormalized likelihoods
GV (2017), (8.47) and Lemma 8.37, pp. 220–221. The log
ratio against the reference need not have positive expectation.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem logWeightBudget_sampleLaw_of_repetition {f : X → ℝ} (hm : Measurable f)
    (hi : Integrable f P) {u : ℝ} {v : ℝ≥0∞} (hu : (∫ x, f x ∂P) ≤ u)
    (hv : evariance f P ≤ v) (n : ℕ)
    {w : (Fin n → X) → ℝ≥0∞}
    (he : ∀ᵐ x ∂sampleLaw P n, w x = ENNReal.ofReal (Real.exp (-(∑ i, f (x i))))) :
    LogWeightBudget (sampleLaw P n) w (n*u) (n*v) := by
  let F := fun i (x : Fin n → X) => f (x i)
  have hf (i) : Measurable (F i) := hm.comp (measurable_pi_apply i)
  have hint (i) : Integrable (F i) (sampleLaw P n) :=
    (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hi
  have ind : iIndepFun F (sampleLaw P n) :=
    iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ => f) (fun _ => hm.aemeasurable)
  have hsum (x : Fin n → X) : (∑ i, F i) x = ∑ i, f (x i) := Finset.sum_apply _ _ _
  refine ⟨∑ i, F i,∫ x, (∑ i, F i) x ∂sampleLaw P n,?_,?_,?_,?_⟩
  · rw [show (∑ i, F i) = fun x => ∑ i, f (x i) from funext hsum]
    exact Finset.measurable_sum _ fun i _ => hf i
  · simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    have hh (i) : (∫ x, F i x ∂sampleLaw P n) ≤ u := by
      have hp := measurePreserving_eval (fun _ : Fin n => P) i
      exact le_trans (le_of_eq ((integral_map hp.measurable.aemeasurable
        hm.aestronglyMeasurable).symm.trans
        (congrArg (fun μ => ∫ x, f x ∂μ) hp.map_eq))) hu
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  · simpa only [hsum] using he
  · rw [← evariance_eq_lintegral_ofReal,evariance_independent_sum hf hint
      (fun _ _ hij => ind.indepFun hij)]
    have hh (i : Fin n) : evariance (F i) (sampleLaw P n) ≤ v :=
      (evariance_pi_eq_evariance (fun _ : Fin n => P) i hm).trans_le hv
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)

theorem logWeightBudget_sampleLaw {q f : X → ℝ} (hm : Measurable f)
    {u : ℝ} (hu : (∫ x, f x ∂P) ≤ u)
    (hv : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P) ≤ ENNReal.ofReal u)
    (hr : ∀ᵐ x ∂P, q x = Real.exp (-f x)) (n : ℕ) :
    LogWeightBudget (sampleLaw P n) (fun x => ENNReal.ofReal (∏ i, q (x i)))
      (n*u) (ENNReal.ofReal (n*u)) := by
  have hn : 0 ≤ᵐ[P] (fun x => f x ^ 2) := Eventually.of_forall fun _ => sq_nonneg _
  have hi := (lintegral_ofReal_ne_top_iff_integrable (hm.aestronglyMeasurable.pow 2) hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)
  have h2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have he : evariance f P ≤ ENNReal.ofReal u := by
    rw [← ofReal_variance h2]
    apply le_trans (ENNReal.ofReal_le_ofReal (variance_le_expectation_sq hm.aestronglyMeasurable))
    rwa [ofReal_integral_eq_lintegral_ofReal hi hn]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]
  refine logWeightBudget_sampleLaw_of_repetition hm (h2.integrable (by norm_num)) hu he n ?_
  have hs : ∀ᵐ x ∂sampleLaw P n, ∀ i : Fin n, q (x i) = Real.exp (-f (x i)) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hr
  filter_upwards [hs] with x hx
  simp only [hx,← Finset.sum_neg_distrib,Real.exp_sum]

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Quadratic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Finite products of experiments

GV (2017), Lemma B.8, p. 523. The sample types and both laws can vary across
coordinates. We use the forward density dP/dQ for information under P.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

/-- Tensorization for nonnegative measurable coordinate functions. -/
theorem lintegral_pi_prod {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi P) = ∏ i, ∫⁻ y, f i y ∂P i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi (μ := P) fun i => (hf i).aemeasurable)
    (fun i => (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval P i).lintegral_comp (hf i)

/-- A coordinatewise change of reference produces the full product law.
No reverse domination is required. -/
theorem pi_withDensity_eq_withDensity_prod {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, (Q i).withDensity (f i) = P i) :
    (Measure.pi Q).withDensity (fun x => ∏ i, f i (x i)) = Measure.pi P := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g := fun i => (s i).indicator (f i)
  calc
    _ = ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi Q := by
      refine lintegral_congr fun x => ?_
      by_cases h : ∀ i, x i ∈ s i
      · rw [indicator_of_mem (show x ∈ univ.pi s from fun i _ => h i)]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) (f i)).symm
      · have hh : x ∉ univ.pi s := fun hx => h fun i => hx i (mem_univ i)
        rw [indicator_of_notMem hh]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm
    _ = _ := by
      rw [lintegral_pi_prod (f := g) (fun i => (hf i).indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hd i, withDensity_apply _ (hs i)]
      exact lintegral_indicator (hs i) (f i)

/-- Radon–Nikodym representation of a product of absolutely continuous laws. -/
theorem pi_density_eq (h : ∀ i, P i ≪ Q i) :
    (Measure.pi Q).withDensity (fun x => ∏ i, (P i).rnDeriv (Q i) (x i)) = Measure.pi P :=
  pi_withDensity_eq_withDensity_prod (fun i => Measure.measurable_rnDeriv (P i) (Q i))
    (fun i => Measure.withDensity_rnDeriv_eq _ _ (h i))

theorem absolutelyContinuous_pi (h : ∀ i, P i ≪ Q i) : Measure.pi P ≪ Measure.pi Q := by
  rw [← pi_density_eq h]
  exact withDensity_absolutelyContinuous _ _

theorem rnDeriv_pi_ae_eq (h : ∀ i, P i ≪ Q i) :
    (Measure.pi P).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi Q]
      fun x => ∏ i, (P i).rnDeriv (Q i) (x i) := by
  rw [← pi_density_eq h]
  exact Measure.rnDeriv_withDensity _ (Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))

/-- The log identity holds under the numerator law. It is generally false on
denominator-only support with a totalized real logarithm. GV B.8, p. 523. -/
theorem llr_pi_ae_eq_sum (h : ∀ i, P i ≪ Q i) :
    llr (Measure.pi P) (Measure.pi Q) =ᵐ[Measure.pi P]
      fun x => ∑ i, llr (P i) (Q i) (x i) := by
  have hp : ∀ᵐ x ∂Measure.pi P, ∀ i, ((P i).rnDeriv (Q i) (x i)).toReal ≠ 0 := by
    refine ae_all_iff.mpr fun i => ?_
    have hi : ∀ᵐ y ∂P i, ((P i).rnDeriv (Q i) y).toReal ≠ 0 := by
      filter_upwards [Measure.rnDeriv_pos (h i), (h i).ae_le (Measure.rnDeriv_ne_top (P i) (Q i))]
        with x hx ht using (ENNReal.toReal_pos hx.ne' ht).ne'
    exact (Measure.quasiMeasurePreserving_eval P i).ae hi
  filter_upwards [(absolutelyContinuous_pi h).ae_le (rnDeriv_pi_ae_eq h), hp] with x hx he
  unfold llr
  rw [hx, ENNReal.toReal_prod, Real.log_prod (fun i _ => he i)]

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem integrable_llr_eval (h : ∀ i, FiniteKL (P i) (Q i)) (i : ι) :
    Integrable (fun x => llr (P i) (Q i) (x i)) (Measure.pi P) :=
  (measurePreserving_eval P i).integrable_comp_of_integrable (finiteKL_integrable_llr (h i))

theorem finiteKL_pi (h : ∀ i, FiniteKL (P i) (Q i)) :
    FiniteKL (Measure.pi P) (Measure.pi Q) := by
  have ha := fun i => absolutelyContinuous_finiteKL (h i)
  exact (finiteKL_iff _ _).mpr ⟨absolutelyContinuous_pi ha,
    (integrable_finsetSum Finset.univ (fun i _ => integrable_llr_eval h i)).congr
      (llr_pi_ae_eq_sum ha).symm⟩

/-- Marginalization can only decrease information, including at infinity. -/
theorem kl_le_pi (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (i : ι) :
    kl (P i) (Q i) ≤ kl (Measure.pi P) (Measure.pi Q) := by
  have he := InformationTheory.klDiv_map_le (Measure.pi P) (Measure.pi Q)
    (measurePreserving_eval P i).measurable
  rw [(measurePreserving_eval P i).map_eq, (measurePreserving_eval Q i).map_eq] at he
  exact he

/-- Exact additivity with no domination or integrability assumptions.
The coordinate family may be empty. GV (2017), Lemma B.8, p. 523. -/
theorem kl_eq_sum (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    kl (Measure.pi P) (Measure.pi Q) = ∑ i, kl (P i) (Q i) := by
  by_cases h : ∀ i, FiniteKL (P i) (Q i)
  · apply (ENNReal.toReal_eq_toReal_iff' (finiteKL_pi h).ne
      (ENNReal.sum_ne_top.mpr fun i _ => (h i).ne)).mp
    rw [kl_toReal_eq_integral_llr _ _ (finiteKL_pi h), ENNReal.toReal_sum (fun i _ => (h i).ne),
      integral_congr_ae (llr_pi_ae_eq_sum (fun i => absolutelyContinuous_finiteKL (h i))),
      integral_finsetSum _ (fun i _ => integrable_llr_eval h i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kl_toReal_eq_integral_llr _ _ (h i)]
    exact (integral_map (measurePreserving_eval P i).measurable.aemeasurable
      (measurable_llr (P i) (Q i)).aestronglyMeasurable).symm.trans
        (congrArg (fun m => ∫ x, llr (P i) (Q i) x ∂m) (measurePreserving_eval P i).map_eq)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have ht : ∞ ≤ kl (P i) (Q i) := le_of_not_gt hi
    exact le_antisymm (le_top.trans (ht.trans
      (Finset.single_le_sum (f := fun j => kl (P j) (Q j)) (fun _ _ => bot_le)
        (Finset.mem_univ i)))) (le_top.trans (ht.trans (kl_le_pi P Q i)))

end NonparametricBayes

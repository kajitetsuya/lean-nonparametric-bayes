/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PoissonProcess
public import NonparametricBayes.SpeciesSampling.RandomMeasureMoments
public import Mathlib.MeasureTheory.Constructions.Projective

/-! # The Laplace transform determines the law of a random measure
GV (2017), Appendix J, p. 594, defines the Laplace functional, and p. 597 uses its uniqueness for completely random measures. The result here is for all random measures. Two laws of random measures are equal if the expectations of exp(-∫ f dN) are equal for every nonnegative measurable function f. The measures may be infinite, and every measurable space is allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.MeasureLaplace
open FinitePoisson PoissonProcess

variable {X : Type*} [MeasurableSpace X]

/-- A bounded coordinate of a measure. -/
def coord (A : {A : Set X // MeasurableSet A}) (N : Measure X) : ℝ := (expNeg (N A.1)).toReal

theorem measurable_coord (A : {A : Set X // MeasurableSet A}) : Measurable (coord A) := (measurable_expNeg.comp (Measure.measurable_coe A.2)).ennreal_toReal

theorem coord_nonneg (A : {A : Set X // MeasurableSet A}) (N : Measure X) : 0 ≤ coord A N := ENNReal.toReal_nonneg

theorem coord_le_one (A : {A : Set X // MeasurableSet A}) (N : Measure X) : coord A N ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (expNeg_le_one _)

/-- The mass as a function of the bounded coordinate. -/
def recover (u : ℝ) : ℝ≥0∞ := (-(ENNReal.log (ENNReal.ofReal u))).toENNReal

theorem measurable_recover : Measurable recover := by
  unfold recover
  exact measurable_ereal_toENNReal.comp (ENNReal.measurable_log.comp ENNReal.measurable_ofReal).neg

theorem recover_eq_measure (A : {A : Set X // MeasurableSet A}) (N : Measure X) :
    recover (coord A N) = N A.1 := by
  rw [recover,coord,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (expNeg_le_one _)),expNeg,← EReal.exp_neg,EReal.log_exp,neg_neg,EReal.toENNReal_coe]

/-- All bounded coordinates. -/
def coords (N : Measure X) (A : {A : Set X // MeasurableSet A}) : ℝ := coord A N

theorem measurable_coords : Measurable (coords (X := X)) := Measurable.of_eval fun A => measurable_coord A

theorem exists_coords_generate {s : Set (Measure X)} (hs : MeasurableSet s) : ∃ t :
    Set ({A : Set X // MeasurableSet A} → ℝ), MeasurableSet t ∧ coords ⁻¹' t = s := by
  let m := MeasurableSpace.comap (coords (X := X)) inferInstance
  have h : @Measurable (Measure X) (Measure X) m Measure.instMeasurableSpace id := by
    refine @Measure.measurable_of_measurable_coe X (Measure X) _ m id fun A hA => ?_
    have h₀ : @Measurable (Measure X) ({A : Set X // MeasurableSet A} → ℝ) m _ coords := comap_measurable _
    have h₁ : @Measurable (Measure X) ℝ m _ fun N => coords N ⟨A,hA⟩ := (measurable_pi_apply (⟨A,hA⟩ : {A : Set X // MeasurableSet A})).comp h₀
    have h₂ := measurable_recover.comp h₁
    refine (congrArg (@Measurable (Measure X) ℝ≥0∞ m _) (funext fun N => ?_)).mp h₂
    exact recover_eq_measure ⟨A,hA⟩ N
  exact h hs

theorem lintegral_moment {ρ : Measure (Measure X)} {n : ℕ} (A : Fin n → {A : Set X // MeasurableSet A}) : ∫ N, ∏ j, coord (A j) N ∂ρ = (∫⁻ N, expNeg (∫⁻ x, ∑ j, (A j).1.indicator (fun _ => (1 : ℝ≥0∞)) x ∂N) ∂ρ).toReal := by
  have hf (j : Fin n) : Measurable ((A j).1.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator (A j).2
  have h₁ (N : Measure X) : ∏ j, coord (A j) N = (expNeg (∫⁻ x, ∑ j, (A j).1.indicator (fun _ => (1 : ℝ≥0∞)) x ∂N)).toReal := by
    rw [lintegral_finsetSum _ fun j _ => hf j,expNeg_sum,ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [lintegral_indicator_const (A j).2,one_mul]
    rfl
  simp_rw [h₁]
  have h₂ : Measurable fun N : Measure X => expNeg (∫⁻ x, ∑ j, (A j).1.indicator (fun _ => (1 : ℝ≥0∞)) x ∂N) := measurable_expNeg.comp (Measure.measurable_lintegral (Finset.measurable_fun_sum _ fun j _ => hf j))
  exact integral_toReal h₂.aemeasurable (ae_of_all _ fun N => (expNeg_le_one _).trans_lt ENNReal.one_lt_top)

/-- Laws of random measures with equal Laplace transforms are equal. -/
theorem law_ext {μ ν : Measure (Measure X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ N, expNeg (∫⁻ x, f x ∂N) ∂μ = ∫⁻ N, expNeg (∫⁻ x, f x ∂N) ∂ν) : μ = ν := by
  classical
  have key (J : Finset {A : Set X // MeasurableSet A}) : (μ.map coords).map J.restrict = (ν.map coords).map J.restrict := by
    have hv : Measurable fun N : Measure X => J.restrict (coords N) := (Finset.measurable_restrict J).comp measurable_coords
    rw [Measure.map_map (Finset.measurable_restrict J) measurable_coords,Measure.map_map (Finset.measurable_restrict J) measurable_coords]
    change μ.map (fun N => J.restrict (coords N)) = ν.map fun N => J.restrict (coords N)
    have : IsProbabilityMeasure (μ.map fun N => J.restrict (coords N)) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (ν.map fun N => J.restrict (coords N)) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let c (j : J) : ℝ := L (Pi.single j 1)
    let Y (N : Measure X) : ℝ := ∑ j : J, c j*coord j.1 N
    have hY : Measurable Y := Finset.measurable_fun_sum _ fun j _ => (measurable_coord j.1).const_mul _
    have hB (N : Measure X) : |Y N| ≤ ∑ j, |c j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (coord_nonneg _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (coord_le_one _ _)
    have hL (N : Measure X) : L (J.restrict (coords N)) = Y N := by
      conv_lhs => rw [← Finset.univ_sum_single (J.restrict (coords N))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h₅ : (Pi.single j (J.restrict (coords N) j) : J → ℝ) = coord j.1 N • Pi.single j (1 : ℝ) := by
        rw [← Pi.single_smul,smul_eq_mul,mul_one]
        rfl
      rw [h₅,map_smul,smul_eq_mul,mul_comm]
    have hm (ρ : Measure (Measure X)) [IsProbabilityMeasure ρ] (n : ℕ) : ∫ N, Y N^n ∂ρ = ∑ p : Fin n → J, (∏ i, c (p i))*∫ N, ∏ i, coord (p i).1 N ∂ρ := by
      have h₁ (N : Measure X) : Y N^n = ∑ p : Fin n → J, (∏ i, c (p i))*∏ i, coord (p i).1 N := by
        rw [Fintype.sum_pow]
        exact Finset.sum_congr rfl fun p _ => Finset.prod_mul_distrib
      simp_rw [h₁]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
      · intro p _
        refine Integrable.const_mul ?_ _
        refine Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ => measurable_coord (p i).1).aestronglyMeasurable 1 (ae_of_all _ fun N => ?_)
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => coord_nonneg _ _)]
        exact Finset.prod_le_one₀ (fun i _ => coord_nonneg _ _) fun i _ => coord_le_one _ _
    have h₇ := RandomMoments.charFun_eq_of_moments (μ := μ) (ν := ν) hY hY hB hB fun n => by
      rw [hm,hm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_moment,lintegral_moment,h _ (Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (p j).1.2)]
    have h₈ (ρ : Measure (Measure X)) : charFunDual (ρ.map fun N => J.restrict (coords N)) L = ∫ N, cexp (Y N*I) ∂ρ := by
      have h₉ : Measurable fun v : J → ℝ => cexp (L v*I) := by fun_prop
      rw [charFunDual_apply,integral_map hv.aemeasurable h₉.aestronglyMeasurable]
      simp only [hL]
    rw [h₈,h₈,h₇]
  have : IsProbabilityMeasure (μ.map coords) := (Measure.isProbabilityMeasure_map_iff measurable_coords.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map coords) := (Measure.isProbabilityMeasure_map_iff measurable_coords.aemeasurable).mpr inferInstance
  have h₁ : μ.map coords = ν.map coords := by
    have (J : Finset {A : Set X // MeasurableSet A}) : IsFiniteMeasure ((ν.map coords).map J.restrict) := inferInstance
    exact IsProjectiveLimit.unique (P := fun J => (ν.map coords).map J.restrict) key fun J => rfl
  ext s hs
  obtain ⟨t,ht,rfl⟩ := exists_coords_generate hs
  rw [← Measure.map_apply measurable_coords ht,h₁,Measure.map_apply measurable_coords ht]

/-- The transform characterizes the Poisson law. -/
theorem poisson_unique {ν : Measure X} [SFinite ν] {μ : Measure (Measure X)} [IsProbabilityMeasure μ]
    (h : ∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ N, expNeg (∫⁻ x, f x ∂N) ∂μ = expNeg (∫⁻ x, 1-expNeg (f x) ∂ν)) : μ = PoissonProcess.law ν :=
  law_ext fun f hf => (h f hf).trans (PoissonProcess.lintegral_law_eq_expNeg ν hf).symm

end NonparametricBayes.MeasureLaplace

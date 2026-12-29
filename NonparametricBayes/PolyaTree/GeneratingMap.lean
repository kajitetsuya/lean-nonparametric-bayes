/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.EntropyTransfer
public import NonparametricBayes.Mixture.InducedSupport

/-! # Coding a measurable space without losing information
GV (2017), §3.5, pp. 37–41, and Theorem 7.1, pp. 165–166.
A code generating the source σ-field suffices. No everywhere
inverse or surjectivity assumption is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : X → Y}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem absolutelyContinuous_of_generating_map (hf : Measurable f) (hg : mX = mY.comap f)
    (ha : P.map f ≪ Q.map f) : P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hh => ?_
  obtain ⟨t,ht,rfl⟩ := (show MeasurableSet[mY.comap f] s from
    (show mX ≤ mY.comap f from hg.le) s hs)
  rw [← Measure.map_apply hf ht]
  exact ha (by rw [Measure.map_apply hf ht];exact hh)

theorem rnDeriv_generating_map_ae_eq (hf : Measurable f) (hg : mX = mY.comap f) (ha : P ≪ Q) :
    P.rnDeriv Q =ᵐ[Q] fun x => (P.map f).rnDeriv (Q.map f) (f x) := by
  let r := (P.map f).rnDeriv (Q.map f)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have he : Q.withDensity (fun x => r (f x)) = P := by
    ext s hs
    obtain ⟨t,ht,rfl⟩ := (show MeasurableSet[mY.comap f] s from hg.le s hs)
    rw [withDensity_apply _ (hf ht),← Measure.map_apply (μ := P) hf ht,
      ← setLIntegral_map ht hr hf]
    rw [← withDensity_apply r ht,show (Q.map f).withDensity r = P.map f from
      Measure.withDensity_rnDeriv_eq _ _ (ha.map hf)]
  have hu := Measure.rnDeriv_withDensity Q (hr.comp hf)
  change (Q.withDensity (fun x => r (f x))).rnDeriv Q =ᵐ[Q] _ at hu
  rw [he] at hu
  exact hu

theorem kl_generating_map (hf : Measurable f) (hg : mX = mY.comap f) :
    kl (P.map f) (Q.map f) = kl P Q := by
  have hp : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf .univ,preimage_univ,measure_univ]⟩
  have hq : IsProbabilityMeasure (Q.map f) := ⟨by rw [Measure.map_apply hf .univ,preimage_univ,measure_univ]⟩
  by_cases ha : P ≪ Q
  · rw [kl,kl,klDiv_eq_lintegral_klFun_of_ac (ha.map hf),klDiv_eq_lintegral_klFun_of_ac ha,
      lintegral_map (by fun_prop) hf]
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_generating_map_ae_eq hf hg ha] with x hx
    rw [hx]
  rw [kl,kl,klDiv_of_not_ac ha,
      klDiv_of_not_ac (mt (absolutelyContinuous_of_generating_map hf hg) ha)]

theorem logMoment_generating_map (hf : Measurable f) (hg : mX = mY.comap f) (k : ℝ) :
    logMoment (P.map f) (Q.map f) k = logMoment P Q k := by
  by_cases ha : P ≪ Q
  · rw [logMoment,logMoment,ite_eq_left (ha.map hf),ite_eq_left ha,
      lintegral_map (by fun_prop) hf]
    refine lintegral_congr_ae ?_
    filter_upwards [ha.ae_le (rnDeriv_generating_map_ae_eq hf hg ha)] with x hx
    simp only [llr_def,hx]
  rw [logMoment,logMoment,ite_eq_right ha,
      ite_eq_right (mt (absolutelyContinuous_of_generating_map hf hg) ha)]

end NonparametricBayes

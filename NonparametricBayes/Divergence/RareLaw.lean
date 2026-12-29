/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Quadratic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A bounded-ratio perturbation on a small event
For GV (2017), equation (8.8), p. 199. Halve the density on the event
and redistribute the removed mass over its complement. The truth may
be any probability measure admitting such an event.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {s : Set X}

def splitFactor (t : ℝ) := (1-t/2)/(1-t)

def rareDensity (P : Measure X) (s : Set X) : X → ℝ≥0∞ :=
  s.piecewise (fun _ => ENNReal.ofReal (1/2)) (fun _ => ENNReal.ofReal (splitFactor (P.real s)))

def rareLaw (P : Measure X) (s : Set X) := P.withDensity (rareDensity P s)

theorem measurable_rareDensity (P : Measure X) (hs : MeasurableSet s) :
    Measurable (rareDensity P s) := Measurable.piecewise hs measurable_const measurable_const

theorem splitFactor_mem_Icc_one {t : ℝ} (ht : t ∈ Icc 0 (1/2)) : splitFactor t ∈ Icc 1 2 := by
  have hp : 0 < 1-t := by linarith [ht.2]
  rw [splitFactor,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [ht.1,ht.2]

theorem isProbabilityMeasure_rareLaw (hs : MeasurableSet s) (ht : P.real s ≤ 1/2) :
    IsProbabilityMeasure (rareLaw P s) := by
  classical
  let t := P.real s
  have hn : 0 ≤ t := measureReal_nonneg
  have hp : 0 < 1-t := by change t ≤ 1/2 at ht; linarith
  have hb : 0 < splitFactor t := zero_lt_one.trans_le (splitFactor_mem_Icc_one ⟨hn,ht⟩).1
  have hc : P sᶜ = ENNReal.ofReal (1-t) := by
    have he := ofReal_measureReal (measure_ne_top P sᶜ)
    rw [measureReal_compl hs] at he
    simpa [t] using he.symm
  have he : P s = ENNReal.ofReal t := (ofReal_measureReal (measure_ne_top P s)).symm
  constructor
  rw [rareLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← lintegral_add_compl _ hs, setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (1/2))
      hs (fun x hx => by simp [rareDensity,hx]),
    setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (splitFactor t)) hs.compl
      (fun x hx => by simp [rareDensity,show x ∉ s from hx,t]),
    setLIntegral_const, setLIntegral_const, he, hc,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2), ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [splitFactor, div_mul_cancel₀ _ hp.ne', show (1:ℝ)/2*t+(1-t/2) = 1 by ring, ENNReal.ofReal_one]

omit [IsProbabilityMeasure P] in
theorem absolutelyContinuous_rareLaw (hs : MeasurableSet s) (ht : P.real s ≤ 1/2) :
    P ≪ rareLaw P s := by
  apply withDensity_absolutelyContinuous' (measurable_rareDensity P hs).aemeasurable
  apply Eventually.of_forall
  intro x
  have hb : 0 < splitFactor (P.real s) :=
    zero_lt_one.trans_le (splitFactor_mem_Icc_one ⟨measureReal_nonneg,ht⟩).1
  by_cases h : x ∈ s
  · simp [rareDensity,h]
  simp [rareDensity,h,hb]

theorem llr_rareLaw_ae_eq_piecewise (hs : MeasurableSet s) (ht : P.real s ≤ 1/2) :
    llr P (rareLaw P s) =ᵐ[P]
      s.piecewise (fun _ => Real.log 2) (fun _ => -Real.log (splitFactor (P.real s))) := by
  have hp := isProbabilityMeasure_rareLaw hs ht
  have hb : 0 < splitFactor (P.real s) :=
    zero_lt_one.trans_le (splitFactor_mem_Icc_one ⟨measureReal_nonneg,ht⟩).1
  have he : (rareLaw P s).rnDeriv P =ᵐ[P] rareDensity P s :=
    Measure.rnDeriv_withDensity _ (measurable_rareDensity P hs)
  filter_upwards [neg_llr (absolutelyContinuous_rareLaw hs ht),he] with x hx hr
  simp only [Pi.neg_apply,llr_def (rareLaw P s) P,hr] at hx
  apply neg_injective
  rw [hx]
  by_cases h : x ∈ s
  · simp [rareDensity,h,Real.log_inv]
  simp [rareDensity,h, ENNReal.toReal_ofReal hb.le]

theorem rareLaw_finiteKL (hs : MeasurableSet s) (ht : P.real s ≤ 1/2) :
    FiniteKL P (rareLaw P s) := by
  have hp := isProbabilityMeasure_rareLaw hs ht
  exact (finiteKL_iff _ _).mpr ⟨absolutelyContinuous_rareLaw hs ht,
    (Integrable.piecewise hs.nullMeasurableSet (integrable_const _) (integrable_const _)).congr
      (llr_rareLaw_ae_eq_piecewise hs ht).symm⟩

end NonparametricBayes

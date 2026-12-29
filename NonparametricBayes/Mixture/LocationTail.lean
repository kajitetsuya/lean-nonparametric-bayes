/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.VariationHellinger
public import NonparametricBayes.GaussianProcess.NormalFourth
public import Mathlib.MeasureTheory.Integral.Prod

/-! # A support obstruction for location mixtures
GV (2017), Lemma 9.11, pp. 243–244 and the tail condition after
(9.10), p. 241. Only the second moment of the perturbation is
used, and the coupling need not be independent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

theorem mass_le_hellinger {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : Set X} (hs : MeasurableSet s) :
    P.real s ≤ Q.real s + 2*√(hellingerSq P Q).toReal := by
  have ht := tvDist_triangle (P.restrict s) (Q.restrict s) 0
  rw [tvDist_zero_right,tvDist_zero_right,measureReal_restrict_apply_univ,
    measureReal_restrict_apply_univ] at ht
  have hv := tvDist_restrict_add_compl (μ := P) (ν := Q) hs
  have hn : 0 ≤ tvDist (P.restrict sᶜ) (Q.restrict sᶜ) := tvDist_nonneg
  linarith [(tvDist_le_hellinger P Q).1.trans (tvDist_le_hellinger P Q).2]

def sumLaw (ρ : Measure (ℝ × ℝ)) : Measure ℝ := ρ.map (fun z => z.1+z.2)

theorem isProbabilityMeasure_sumLaw (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (sumLaw ρ) :=
  ⟨by rw [sumLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem sumLaw_tail_le {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ]
    {a : ℝ} (ha : ∀ᵐ z ∂ρ, z.1 ≤ a) (hi : Integrable (fun z => z.2^2) ρ) :
    (sumLaw ρ).real (Ici (a+1)) ≤ ∫ z, z.2^2 ∂ρ := by
  let s := (fun z : ℝ × ℝ => z.1+z.2) ⁻¹' Ici (a+1)
  have hs : MeasurableSet s := measurableSet_Ici.preimage (by fun_prop)
  have he : (sumLaw ρ).real (Ici (a+1)) = ρ.real s := by
    rw [sumLaw,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [he,← integral_indicator_one hs]
  refine integral_mono_ae ((integrable_const (1:ℝ)).indicator hs) hi ?_
  filter_upwards [ha] with z hz
  by_cases hx : z ∈ s
  · rw [indicator_of_mem hx]
    change a+1 ≤ z.1+z.2 at hx
    change 1 ≤ z.2^2
    nlinarith
  rw [indicator_of_notMem hx]
  exact sq_nonneg _

theorem gaussian_location_tail_le {F : Measure ℝ} [IsProbabilityMeasure F]
    (v : ℝ≥0) {a : ℝ} (h : ∀ᵐ z ∂F, z ≤ a) :
    (sumLaw (F.prod (gaussianReal 0 v))).real (Ici (a+1)) ≤ v := by
  refine (sumLaw_tail_le (Measure.quasiMeasurePreserving_fst.ae h)
    ((normal_pow_integrable 0 v 2).comp_snd F)).trans_eq ?_
  rw [integral_fun_snd (fun x : ℝ => x^2),normal_second_eq,probReal_univ,one_smul]

end NonparametricBayes

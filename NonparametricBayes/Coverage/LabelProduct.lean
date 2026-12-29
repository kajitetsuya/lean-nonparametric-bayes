/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SegmentEvidence
public import NonparametricBayes.Coverage.GeometricLabels

/-! # The full evidence of a geometric mixture
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 1, PDF pp. 11–12. The first label outside the prescribed cutoff supplies a lower bound on omitted evidence. The entire retained part has an upper bound independent of the cutoff.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology
attribute [local instance] isProbabilityMeasure_openUniform

/-- A parameter: a model label together with a real coordinate. -/
abbrev Point := ℕ × ℝ

/-- The prior with a geometric law on the label and an independent uniform coordinate on `(0, 1)`.
-/
def productPrior : Measure Point := labels.prod openUniform

theorem isProbabilityMeasure_productPrior : IsProbabilityMeasure productPrior := by
  unfold productPrior;infer_instance
attribute [instance] isProbabilityMeasure_productPrior

def exceptional (n : ℝ) : Set Point := Set.Ici (firstOmitted n) ×ˢ (Set.univ : Set ℝ)

theorem measurableSet_exceptional (n : ℝ) : MeasurableSet (exceptional n) :=
  measurableSet_Ici.prod MeasurableSet.univ

def stretch (n : ℝ) (j : ℕ) := if j = 0 then 1 else n^(j+1)

theorem stretch_ge {n : ℝ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ stretch n j := by
  unfold stretch;split
  · exact le_rfl
  exact one_le_pow₀ hn

def segmentWeight (n : ℝ) (z : Point) :=
  if firstOmitted n ≤ z.1 then (1:ℝ≥0∞) else ordinary n (stretch n z.1) z.2

theorem segment_measurable (n : ℝ) : Measurable (segmentWeight n) := by
  have hh : Measurable (stretch n) := measurable_of_countable _
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const ?_
  unfold ordinary;fun_prop

theorem lintegral_restrict_productPrior_eq (n : ℝ) :
    (∫⁻ z in exceptional n, segmentWeight n z ∂productPrior) = labels (Ici (firstOmitted n)) := by
  have he : ∀ᵐ z ∂productPrior.restrict (exceptional n), segmentWeight n z = 1 :=
    (ae_restrict_mem (measurableSet_exceptional n)).mono fun _ hz => by
      rw [segmentWeight,ite_eq_left (show firstOmitted n ≤ _ from hz.1)]
  rw [lintegral_congr_ae he,setLIntegral_const,one_mul,productPrior,exceptional,
    Measure.prod_prod,measure_univ,mul_one]

theorem retained_part_le {n : ℝ} (hn : 1 ≤ n) :
    (∫⁻ z in (exceptional n)ᶜ, segmentWeight n z ∂productPrior) ≤
      ENNReal.ofReal (2*n^(-(1/4):ℝ)) := by
  let g := fun z : Point => ordinary n (stretch n z.1) z.2
  have hm : Measurable g := by
    have hh : Measurable (stretch n) := measurable_of_countable _
    unfold g ordinary;fun_prop
  have he : ∀ᵐ z ∂productPrior.restrict (exceptional n)ᶜ, segmentWeight n z = g z := by
    filter_upwards [ae_restrict_mem (measurableSet_exceptional n).compl] with z hz
    unfold segmentWeight g
    exact ite_eq_right (show ¬firstOmitted n ≤ z.1 from fun h => hz ⟨h,mem_univ _⟩)
  rw [lintegral_congr_ae he]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [productPrior,lintegral_prod _ hm.aemeasurable]
  exact (lintegral_mono (fun j => ordinary_rate_le hn (stretch_ge hn j))).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])

end NonparametricBayes.SieveCoverage

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalProduct
public import Mathlib.Analysis.Convex.Basic

/-! # An initial dimension-dependent Gaussian comparison
GV (2017), Proposition 11.19, p. 319 and Lemma K.12.
This auxiliary estimate will be sharpened by rotation. Move
a set by half its difference from one nearly minimum-energy
point. A unit of slack avoids a compactness assumption.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {J : Type*} [Fintype J]

def standardRows (J : Type*) [Fintype J] := normalProduct (fun _ : J => 0) (fun _ => 1)

def compressedRows (p : J → ℝ) := normalProduct (fun i => -p i/2) (fun _ => 1/4)

theorem isProbabilityMeasure_standardRows (J : Type*) [Fintype J] :
    IsProbabilityMeasure (standardRows J) := by unfold standardRows;infer_instance

theorem isProbabilityMeasure_compressedRows (p : J → ℝ) :
    IsProbabilityMeasure (compressedRows p) := by unfold compressedRows;infer_instance

attribute [local instance] isProbabilityMeasure_standardRows isProbabilityMeasure_compressedRows

def compressPoint (p x : J → ℝ) (i : J) := (x i-p i)/2

def rowEnergy (x : J → ℝ) := ∑ i, (x i)^2

omit [Fintype J] in
theorem compressPoint_measurable (p : J → ℝ) : Measurable (compressPoint p) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).sub measurable_const).div_const _

theorem map_compressPoint_eq_compressedRows (p : J → ℝ) :
    (standardRows J).map (compressPoint p) = compressedRows p := by
  let f := fun i (x : ℝ) => (x-p i)/2
  have he (i) : (gaussianReal 0 1).map (f i) = gaussianReal (-p i/2) (1/4) := by
    have hi : f i = (fun y : ℝ => y*(1/2)) ∘ (fun x => x-p i) := by
      ext x
      simp [f,div_eq_mul_inv]
    rw [hi,← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_sub_const,
      gaussianReal_map_mul_const]
    norm_num
    congr 1
    ring
  unfold standardRows compressedRows normalProduct compressPoint
  rw [Measure.pi_map_pi (f := f) (fun i => (show Measurable (f i) by unfold f;fun_prop).aemeasurable)]
  simp_rw [he]

theorem llr_gaussianReal_ae_eq_log (p : ℝ) :
    llr (gaussianReal (-p/2) (1/4)) (gaussianReal 0 1) =ᵐ[gaussianReal (-p/2) (1/4)]
      fun y => log 2 + (y^2-(2*y+p)^2)/2 := by
  have ht :=
      llr_gaussianReal_ae_eq_normalKL (-p/2) 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)
        (by norm_num : (1:ℝ≥0) ≠ 0)
  refine ht.trans (.of_forall fun x => ?_)
  have he : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  norm_num [normalKL,quadraticNoise]
  rw [he]
  ring

theorem llr_compressedRows_ae_eq_card (p : J → ℝ) :
    llr (compressedRows p) (standardRows J) =ᵐ[compressedRows p] fun y =>
      Fintype.card J*log 2 + (rowEnergy y-rowEnergy (fun i => 2*y i+p i))/2 := by
  let Q := fun i => gaussianReal (-p i/2) (1/4)
  have he : ∀ᵐ y ∂compressedRows p, ∀ i,
      llr (Q i) (gaussianReal 0 1) (y i) = log 2 + ((y i)^2-(2*y i+p i)^2)/2 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval Q i).quasiMeasurePreserving.ae
      (llr_gaussianReal_ae_eq_log (p i))
  have hh := llr_pi_ae_eq_sum (P := Q) (Q := fun _ => gaussianReal 0 1)
    (fun _ => absolutelyContinuous_gaussianReal _ _ (by norm_num) (by norm_num))
  filter_upwards [he,hh] with y hy hv
  unfold compressedRows standardRows normalProduct
  rw [hv]
  simp_rw [hy]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_div,Finset.sum_sub_distrib]
  rfl

theorem compressedRows_equivalent (p : J → ℝ) :
    compressedRows p ≪ standardRows J ∧ standardRows J ≪ compressedRows p := by
  unfold compressedRows standardRows normalProduct
  exact ⟨absolutelyContinuous_pi
      (fun _ => absolutelyContinuous_gaussianReal _ _ (by norm_num) (by norm_num)),
    absolutelyContinuous_pi
      (fun _ => absolutelyContinuous_gaussianReal _ _ (by norm_num) (by norm_num))⟩

end NonparametricBayes

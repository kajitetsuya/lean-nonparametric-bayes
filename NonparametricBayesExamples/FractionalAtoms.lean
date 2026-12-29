/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.Support
public import NonparametricBayesExamples.InteriorGeometry
public import NonparametricBayes.Fractional.FractionalKernel
public import NonparametricBayes.Divergence.AtomicGeometry

/-! # Two-point experiments for the fractional-posterior bound
GV (2017), Theorem 8.43, pp. 227–228. The false label is the truth.
The true label is the sole competing model. Densities are atom masses
relative to counting measure on Bool.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

def twoModels (P Q : Measure Bool) (θ : Bool) := if θ then Q else P

def powerPosterior (P Q : Measure Bool) (a α : ℝ) (x : Bool) :=
  weightedUpdate (coin a) (fun θ => powerWeight (twoModels P Q θ {x}) α) (coin a)

theorem point_transform {p β : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hb : β ∈ Ioo (0:ℝ) 1) :
    hellingerTransform (Measure.dirac true) (coin p) β = p^(1-β) := by
  have hu : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.le⟩
  have ht : coin p {true} ≠ 0 := by
    rw [coin_true hu]; exact (ENNReal.ofReal_pos.mpr hp.1).ne'
  have hf : coin p {false} ≠ 0 := by
    rw [coin_false hu]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).ne'
  have ha := absolutelyContinuous_finiteKL (point_finiteKL ht)
  have h := lintegral_eq_ofReal_hellingerTransform (coin p) (Measure.dirac true) hb
  rw [lintegral_fintype,Fintype.sum_bool,rnDeriv_at_atom_eq ha ht (measure_ne_top _ _),
    rnDeriv_at_atom_eq ha hf (measure_ne_top _ _),coin_true hu,coin_false hu] at h
  simp only [Measure.dirac_apply_of_mem (mem_singleton true),Measure.dirac_apply,indicator_apply,
    mem_singleton_iff,Bool.true_eq_false,ite_false,ENNReal.zero_div,ENNReal.toReal_zero,
    Real.zero_rpow hb.1.ne', ENNReal.ofReal_zero,zero_mul,add_zero,one_div,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.1.le] at h
  have he := congrArg ENNReal.toReal h.symm
  rw [ENNReal.toReal_ofReal (transform_nonneg _ _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by exact inv_nonneg.mpr hp.1.le) _),
    ENNReal.toReal_ofReal hp.1.le,Real.inv_rpow hp.1.le] at he
  rw [he,Real.rpow_sub hp.1,Real.rpow_one,div_eq_mul_inv,mul_comm]

theorem point_transform_log {p β : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hb : β ∈ Ioo (0:ℝ) 1) :
    negativeLogTransform (Measure.dirac true) (coin p) β =
      ENNReal.ofReal ((1-β)*(-Real.log p)) := by
  rw [negativeLogTransform,point_transform hp hb,
    ite_eq_right (Real.rpow_pos_of_pos hp.1 _).ne',Real.log_rpow hp.1,mul_neg]

theorem powerPosterior_atom (P Q : Measure Bool) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    {x : Bool} (hp : 0 < (P {x}).toReal) (α : ℝ) :
    powerPosterior P Q a α x {true} =
      ENNReal.ofReal (((Q {x}).toReal^α*a) /
        ((Q {x}).toReal^α*a + (P {x}).toReal^α*(1-a))) := by
  let w := fun θ => powerWeight (twoModels P Q θ {x}) α
  have hu : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  have h1 := ha.1
  have h2 := sub_pos.mpr ha.2
  have hn : 0 ≤ (Q {x}).toReal^α := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have he : (∫⁻ θ, w θ ∂coin a) =
      ENNReal.ofReal ((Q {x}).toReal^α*a + (P {x}).toReal^α*(1-a)) := by
    rw [lintegral_fintype,Fintype.sum_bool,coin_true hu,coin_false hu]
    simp only [w,powerWeight,twoModels,ite_true,Bool.false_eq_true,ite_false,
      ← ENNReal.ofReal_mul hn,← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le α),
      ENNReal.ofReal_add (mul_nonneg hn h1.le) (mul_nonneg (Real.rpow_nonneg hp.le α) h2.le)]
  have hz : (∫⁻ θ, w θ ∂coin a) ∈ Ioo (0:ℝ≥0∞) ∞ := by
    rw [he]
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩
  change weightedUpdate (coin a) w (coin a) {true} = _
  rw [weightedUpdate_apply hz (measurableSet_singleton _),he,Measure.restrict_singleton,
    lintegral_smul_measure,lintegral_dirac,smul_eq_mul,coin_true hu,mul_comm,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hn]
  rfl

end NonparametricBayes.Examples

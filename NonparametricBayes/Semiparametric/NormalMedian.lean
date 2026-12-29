/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.QuantileMap
public import NonparametricBayes.Semiparametric.LaplaceExt

/-! # Quantile symmetry, scaling, and the median
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20. The scaling law holds for arbitrary posterior atoms. Positive limiting variance ensures strict crossing.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

variable {p : ℝ} {v : ℝ≥0}

theorem inverseCDF_eq_inverseCDF_sub (P : Measure ℝ) [IsProbabilityMeasure P] {u : ℝ} (hu : 0 < u)
    (m : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    inverseCDF (P.map fun x => u*(x-m)) p = u*(inverseCDF P p-m) := by
  let f := fun x : ℝ => u*(x-m)
  have he (x) : inverseCDF (P.map f) p ≤ x ↔ u*(inverseCDF P p-m) ≤ x := by
    rw [inverseCDF_le_iff_le_cdf _ hp,← le_div_iff₀' hu,sub_le_iff_le_add,
        inverseCDF_le_iff_le_cdf _ hp,
      cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,
      Measure.map_apply (by unfold f;fun_prop) measurableSet_Iic]
    have hx : f ⁻¹' Iic x = Iic (x/u+m) := by
      ext y
      simp only [mem_preimage,mem_Iic,f,← le_div_iff₀' hu,sub_le_iff_le_add]
    rw [hx]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem normal_reflection_eq (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
  rw [gaussianReal_map_neg,neg_zero]

theorem cdf_gaussianReal_eq (hv : 0 < v) (x : ℝ) :
    cdf (gaussianReal 0 v) (-x) = 1-cdf (gaussianReal 0 v) x := by
  let P := gaussianReal 0 v
  have h : P (Iic (-x)) = P (Ici x) := by
    calc
      _ = P.map (fun x => -x) (Iic (-x)) := by unfold P;rw [normal_reflection_eq]
      _ = _ := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext y
        simp
  have hz : P {x} = 0 := gaussianReal_absolutelyContinuous 0 hv.ne' (measure_singleton _)
  rw [← measure_congr (Ioi_ae_eq_Ici' hz)] at h
  rw [cdf_eq_real,cdf_eq_real,measureReal_def,h]
  change P.real (Ioi x) = 1-P.real (Iic x)
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]

theorem inverseCDF_eq_neg_inverseCDF (hv : 0 < v) (hp : p ∈ Ioo (0:ℝ) 1) :
    inverseCDF (gaussianReal 0 v) (1-p) = -inverseCDF (gaussianReal 0 v) p := by
  have hq : 1-p ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  apply (cdf_strictMono_of_volume_ac (gaussianReal_absolutelyContinuous' 0 hv.ne')).injective
  rw [cdf_gaussianReal_eq hv,CredibleInterval.cdf_inverseCDF_eq hp
    (gaussianReal_absolutelyContinuous 0 hv.ne' (measure_singleton _)),
    CredibleInterval.cdf_inverseCDF_eq hq
      (gaussianReal_absolutelyContinuous 0 hv.ne' (measure_singleton _))]

theorem inverseCDF_eq_zero (hv : 0 < v) : inverseCDF (gaussianReal 0 v) (1/2) = 0 := by
  have h := inverseCDF_eq_neg_inverseCDF hv (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  linarith

end NonparametricBayes.FractionalPosterior

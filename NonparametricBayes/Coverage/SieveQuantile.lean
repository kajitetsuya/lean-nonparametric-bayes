/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InverseCDF
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Minimal credible radii for data-dependent losses
Rousseau and Szabó, arXiv:1609.05067v4, equations (5) and (18), PDF pp. 6 and 14. The generalized inverse is meaningful at atoms. In particular the smallest closed ball may already have radius zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {p u : ℝ} {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ}

def radius (P : Measure X) (f : X → ℝ) (p : ℝ) := inverseCDF (P.map f) p

theorem radius_le_iff (hf : Measurable f) (hp : p ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    radius P f p ≤ r ↔ p ≤ P.real {x | f x ≤ r} := by
  rw [radius,inverseCDF_le_iff_le_cdf _ hp,cdf_eq_real,measureReal_def,
      Measure.map_apply hf measurableSet_Iic]
  rfl

theorem le_content (hf : Measurable f) (hp : p ∈ Ioo (0:ℝ) 1) :
    p ≤ P.real {x | f x ≤ radius P f p} :=
  (radius_le_iff hf hp _).mp le_rfl

theorem lt_lower_bound (hf : Measurable f) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : P.real {x | f x ≤ u} < p) : u < radius P f p :=
  lt_of_not_ge fun he => h.not_ge ((radius_le_iff hf hp u).mp he)

theorem radius_nonneg (hf : Measurable f) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : ∀ᵐ x ∂P, 0 ≤ f x) : 0 ≤ radius P f p := by
  by_contra! ht
  have he : P {x | f x ≤ radius P f p} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (h.mono fun _ hx => (ht.trans_le hx).not_ge)
  have hh := le_content (P := P) hf hp
  rw [measureReal_def,he,ENNReal.toReal_zero] at hh
  exact hp.1.not_ge hh

theorem radius_measurable (K : Kernel Y X) [IsMarkovKernel K]
    {d : Y → X → ℝ} (hd : Measurable (Function.uncurry d)) (hp : p ∈ Ioo (0:ℝ) 1) :
    Measurable (fun y => radius (K y) (d y) p) := by
  have hm (y : Y) : Measurable (d y) :=
    hd.comp (show Measurable (fun x : X => (y,x)) by fun_prop)
  apply measurable_of_Iic
  intro r
  simp only [preimage,mem_Iic,fun y => radius_le_iff (P := K y) (hm y) hp r,measureReal_def]
  have he : Measurable (fun y => K y {x | d y x ≤ r}) := by
    have hs : MeasurableSet {z : Y × X | d z.1 z.2 ≤ r} := measurableSet_le hd measurable_const
    have hh := (show Measurable (fun _ : Y × X => (1:ℝ≥0∞)) from measurable_const).indicator hs
    have ht := hh.lintegral_kernel_prod_right' (κ := K)
    have eq (y : Y) : (∫⁻ x, {z : Y × X | d z.1 z.2 ≤ r}.indicator
        (fun _ => (1:ℝ≥0∞)) (y,x) ∂K y) = K y {x | d y x ≤ r} := by
      change (∫⁻ x, {x | d y x ≤ r}.indicator (fun _ => (1:ℝ≥0∞)) x ∂K y) = _
      rw [lintegral_indicator (show MeasurableSet {x | d y x ≤ r} from
        measurableSet_le (hm y) measurable_const),setLIntegral_const,one_mul]
    simp_rw [eq] at ht
    exact ht
  exact measurableSet_le measurable_const he.ennreal_toReal

end NonparametricBayes.SieveCoverage

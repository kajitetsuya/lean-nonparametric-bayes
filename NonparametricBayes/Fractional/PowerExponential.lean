/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FixedTailLaw
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Normalized power-exponential coefficient laws
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equation (3), PDF p. 4, and Lemma 9, PDF p. 56.
A direct change of scale gives a uniform exponential moment
identity even for powers tending to zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology

def shape (p x : ℝ) := e (-((|x|^p)/p))

def Z (p : ℝ) := ∫⁻ x, shape p x

/-- The normalized law with density proportional to `exp (-|x| ^ p / p)`. -/
def law (p : ℝ) := volume.withDensity (fun x => (Z p)⁻¹ * shape p x)

variable {p : ℝ}

theorem shape_measurable (p : ℝ) : Measurable (shape p) := by
  unfold shape e
  fun_prop

theorem half_normalizer_eq (hp : 0 < p) :
    (∫⁻ x in Ioi 0, shape p x) = ENNReal.ofReal ((1/p)^(-1/p)*Gamma (1/p+1)) := by
  have hi : IntegrableOn (fun x : ℝ => exp (-(1/p)*x^p)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0)
      hp (by positivity : 0 < 1/p)
  rw [← integral_exp_neg_mul_rpow hp (by positivity : 0 < 1/p),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [shape,e,abs_of_pos (show 0 < x from hx)]
  congr 2
  ring

theorem Z_mem_Ioo_zero (hp : 0 < p) : Z p ∈ Ioo 0 ∞ := by
  have he : (∫⁻ x in Iio 0, shape p x) = ∫⁻ x in Ioi 0, shape p x := by
    rw [← lintegral_indicator measurableSet_Iio,← lintegral_indicator measurableSet_Ioi]
    have hs := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
      ((shape_measurable p).indicator (measurableSet_Ioi (a := (0:ℝ))))
    refine Eq.trans (lintegral_congr fun x => ?_) hs
    change (Iio (0:ℝ)).indicator (shape p) x = (Ioi (0:ℝ)).indicator (shape p) (-x)
    simp [indicator_apply,shape]
  rw [Z,← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))),compl_Ioi,
    ← Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume)),he,half_normalizer_eq hp]
  have hg := Gamma_pos_of_pos (by positivity : 0 < 1/p+1)
  exact ⟨by positivity,by finiteness⟩

theorem isProbabilityMeasure_law (hp : 0 < p) : IsProbabilityMeasure (law p) := by
  obtain ⟨hl,hu⟩ := Z_mem_Ioo_zero hp
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    lintegral_const_mul _ (shape_measurable _)]
  exact ENNReal.inv_mul_cancel hl.ne' hu.ne

theorem law_exponential_eq (hp : 0 < p) :
    (∫⁻ x, e (|x|^p/(2*p)) ∂law p) = ENNReal.ofReal ((2:ℝ)^(1/p)) := by
  let c := (2:ℝ)^(1/p)
  have hc : 0 < c := by unfold c;positivity
  have he : c^p = 2 := by
    unfold c
    rw [← rpow_mul (by norm_num),one_div_mul_cancel hp.ne',rpow_one]
  have hd : Measurable (fun x => (Z p)⁻¹ * shape p x) := measurable_const.mul (shape_measurable p)
  have hg : Measurable (fun x : ℝ => e (|x|^p/(2*p))) := by unfold e;fun_prop
  have hi (x : ℝ) : shape p x * e (|x|^p/(2*p)) = shape p (c⁻¹ • x) := by
    rw [shape,shape,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hc),
      mul_rpow (by positivity) (abs_nonneg _),inv_rpow hc.le,he,← e_add]
    congr 1
    field_simp
    ring
  rw [law,lintegral_withDensity_eq_lintegral_mul _ hd hg]
  simp only [Pi.mul_apply,mul_assoc,hi]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Z_mem_Ioo_zero hp).1.ne'),
    ← lintegral_map (shape_measurable p) (show Measurable (fun x : ℝ => c⁻¹ • x) by fun_prop),
    Measure.map_addHaar_smul _ (inv_ne_zero hc.ne'),lintegral_smul_measure,smul_eq_mul]
  rw [Module.finrank_self,pow_one,inv_inv,abs_of_pos hc,mul_left_comm]
  change ENNReal.ofReal c * ((Z p)⁻¹*Z p) = ENNReal.ofReal c
  rw [ENNReal.inv_mul_cancel (Z_mem_Ioo_zero hp).1.ne' (Z_mem_Ioo_zero hp).2.ne,mul_one]

end NonparametricBayes.TemperedPosterior

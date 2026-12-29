/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BoundaryInterval

/-! # An identifiable experiment at a zero derivative
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20. A row-dependent (triangular-array) uniform prior on (0,1/√n) and the square functional give a boundary example with an ordinary normal experiment. All positive sample sizes have finite positive evidence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

variable {s a : ℝ}

def variance (s : ℝ) : ℝ≥0 := ⟨(s⁻¹)^2,sq_nonneg _⟩

theorem variance_pos (hs : 0 < s) : 0 < variance s :=
  show 0 < (s⁻¹)^2 by positivity

def observation (s x : ℝ) := gaussianReal x (variance s)

theorem observation_injective (s : ℝ) : Function.Injective (observation s) :=
  fun _ _ h => (gaussianReal_ext_iff.mp h).1

theorem map_observation_eq_gaussianReal_zero (hs : 0 < s) :
    (observation s 0).map (fun y => s*y) = gaussianReal 0 1 := by
  rw [observation,gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  change s^2*(s⁻¹)^2 = _
  rw [← mul_pow,mul_inv_cancel₀ hs.ne',one_pow,NNReal.coe_one]

theorem hasDerivAt_sq : HasDerivAt (fun x : ℝ => x^2) 0 0 := by
  simpa using! (hasDerivAt_id' (0:ℝ)).pow 2

def normalWeight (s y x : ℝ) := gaussianPDF x (variance s) y

theorem normal_weight_measurable (s : ℝ) : Measurable (Function.uncurry (normalWeight s)) :=
  measurable_uncurry_gaussianPDF.comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))

theorem gaussian_evidence_mem_Ioo (hs : 0 < s) (ha : 0 < a) (y : ℝ)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∫⁻ x, weight (normalWeight s y) a x ∂P) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hv := (variance_pos hs).ne'
  have he (x : ℝ) : weight (normalWeight s y) a x =
      ENNReal.ofReal ((gaussianPDFReal x (variance s) y)^a) := by
    rw [weight,normalWeight,powerWeight,gaussianPDF,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  constructor
  · by_contra! h
    have hm : Measurable (normalWeight s y) :=
      by
        change Measurable (fun x : ℝ => gaussianPDF x (variance s) y)
        exact measurable_uncurry_gaussianPDF.comp
          (measurable_id'.prodMk ((measurable_const (a := variance s)).prodMk
            (measurable_const (a := y))))
    obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff (measurable_weight hm a)).mp
      (le_bot_iff.mp h)).exists
    change weight (normalWeight s y) a x = 0 at hx
    rw [he] at hx
    exact (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (gaussianPDFReal_pos _ _ _ hv) a)).ne' hx
  have hu (x : ℝ) : gaussianPDFReal x (variance s) y ≤
      (√(2*π*(variance s:ℝ)))⁻¹ := by
    unfold gaussianPDFReal
    refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ =>
    ENNReal.ofReal ((√(2*π*(variance s:ℝ)))⁻¹ ^ a)) fun x => ?_) (by simp)
  rw [he]
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (gaussianPDFReal_nonneg _ _ _) (hu x) ha.le)

end NonparametricBayes.FractionalPosterior

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DeleteAverage

/-! # From scalar prediction laws to conditional integrated loss
Rosa, arXiv:2512.20503v1, Theorem 1. An estimator may use a function space of any type.
Only its one-point distributions enter the second moment bound.
The external noise need not have a Gaussian distribution.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open Matrix EmpiricalGram

variable {X F I Ω : Type*} [MeasurableSpace F] [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix I I ℝ} {V : ℝ} {ξ : I → Ω → ℝ} {v : I → ℝ}

theorem forecast_measurable (M : Matrix I I ℝ) (V : ℝ) (g : I → ℝ)
    (hm : ∀ j, Measurable (ξ j)) (i) : Measurable (forecast M g V i ξ) := by
  refine measurable_gaussianReal.comp (Measurable.prodMk ?_ measurable_const)
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (measurable_const.add (hm j))

def pointLoss (q : X → F → ℝ) (g : X → ℝ) (z : X) (f : F) :=
  ENNReal.ofReal ((q z f-g z)^2)

theorem pointLoss_measurable [MeasurableSpace X] {q : X → F → ℝ} {g : X → ℝ}
    (hq : Measurable (Function.uncurry q)) (hg : Measurable g) :
    Measurable (Function.uncurry (pointLoss q g)) :=
  ((hq.sub (hg.comp measurable_fst)).pow_const 2).ennreal_ofReal

theorem lintegral_eq_ofReal_deletedRisk (hm : M.PosSemidef) (hv : 0 ≤ V)
    (g : I → ℝ) (hξ : ∀ j, Measurable (ξ j))
    (hi : ∀ j, Integrable (ξ j) P) (h : ∀ j, (∫ x, ξ j x ∂P) = 0)
    (hj : ∀ j k, Integrable (fun x => ξ j x*ξ k x) P)
    (hc : ∀ j k, (∫ x, ξ j x*ξ k x ∂P) = if j = k then v j else 0)
    (i : I) {q : F → ℝ} (hq : Measurable q)
    {Q : Measure F} (he : Q.map q = P.bind (forecast M g V i ξ)) :
    (∫⁻ f, ENNReal.ofReal ((q f-g i)^2) ∂Q) = ENNReal.ofReal (deletedRisk M g v V i) := by
  have hh : Measurable (fun z : ℝ => ENNReal.ofReal ((z-g i)^2)) := by fun_prop
  rw [← lintegral_map hh hq,he,Measure.lintegral_bind
    (forecast_measurable M V g hξ i).aemeasurable hh.aemeasurable]
  exact lintegral_forecast_eq_ofReal_deletedRisk hm hv g hi h hj hc i

end NonparametricBayes.RidgeRegression

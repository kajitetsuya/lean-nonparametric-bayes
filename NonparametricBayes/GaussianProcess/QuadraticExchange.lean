/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ExchangeUpdate

/-! # Coordinate changes in Gaussian likelihoods
Rosa, arXiv:2512.20503v1, Theorem 1, p. 6. A positive prior precision, a nonnegative
information count, and a real response total parameterize a whole
family of one-coordinate updates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open TemperedPosterior

def posteriorVariance (V a c : ℝ) := (V/(c+V*a)).toNNReal
def priorVariance (a : ℝ) := (1/a).toNNReal
def posteriorMean (V a c z : ℝ) := z/(c+V*a)
def pointChange (V a c z x : ℝ) :=
  logChange (posteriorMean V a c z) (posteriorVariance V a c) (priorVariance a) x

variable {V a c : ℝ}

theorem priorVariance_pos (ha : 0 < a) : 0 < priorVariance a :=
  Real.toNNReal_pos.mpr (by positivity)

theorem posteriorVariance_pos (hv : 0 < V) (ha : 0 < a) (hc : 0 ≤ c) :
    0 < posteriorVariance V a c := Real.toNNReal_pos.mpr (by positivity)

theorem pointChange_diff (hv : 0 < V) (ha : 0 < a) (hc : 0 ≤ c) (z x y : ℝ) :
    pointChange V a c z x - pointChange V a c z y =
      ((x-y)*z-c*(x^2-y^2)/2)/V := by
  have hw := (posteriorVariance_pos hv ha hc).ne'
  have hp := (priorVariance_pos ha).ne'
  unfold pointChange logChange
  rw [log_gaussianPDFReal_eq_neg _ _ hw,log_gaussianPDFReal_eq_neg _ _ hp,
    log_gaussianPDFReal_eq_neg _ _ hw,log_gaussianPDFReal_eq_neg _ _ hp]
  simp only [posteriorMean,posteriorVariance,priorVariance,
    Real.coe_toNNReal _ (by positivity : 0 ≤ V/(c+V*a)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 1/a)]
  have hd := add_pos_of_nonneg_of_pos hc (mul_pos hv ha)
  field_simp
  ring

variable {I : Type*} [DecidableEq I]

def law (a : I → ℝ) := Measure.infinitePi (fun i => gaussianReal 0 (priorVariance (a i)))
def fitted (V : ℝ) (a c z : I → ℝ) :=
  Measure.infinitePi (fun i => gaussianReal (posteriorMean V (a i) (c i) (z i))
    (posteriorVariance V (a i) (c i)))

theorem gaussian_product_update_eq (hv : 0 < V) {a c z : I → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i)
    {L : (I → ℝ) → ℝ} (hl : Measurable L) (hb : ∀ f, L f ≤ 0)
    (he : ∀ i f x, L (Function.update f i x)-L f =
      ((x-f i)*z i-c i*(x^2-(f i)^2)/2)/V) :
    weightedUpdate (law a) (fun f => ENNReal.ofReal (exp (L f))) (law a) = fitted V a c z := by
  unfold law fitted
  refine weightedUpdate_eq_infinitePi _ _
    (r := fun i x => ENNReal.ofReal (exp (pointChange V (a i) (c i) (z i) x))) ?_ ?_
    hl.exp.ennreal_ofReal (likelihood_valid _ hl hb) ?_
  · intro i
    unfold pointChange logChange
    fun_prop
  · intro i
    exact normalized_change_eq _ (posteriorVariance_pos hv (ha i) (hc i)).ne'
      (priorVariance_pos (ha i)).ne'
  intro i f x
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add]
  congr 2
  linarith [he i f x,pointChange_diff hv (ha i) (hc i) (z i) x (f i)]

end NonparametricBayes.RidgeRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MomentCharge
public import NonparametricBayes.Mixture.NormalizedEnergy
public import Mathlib.MeasureTheory.Integral.Prod

/-! # A common integrable envelope for scaled perturbations
GV (2017), (9.9)–(9.10), p. 241, and Lemma 9.11, pp. 243–244.
The input uses relative moments under the probability law.
Independent direction factors can have different exponents.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
variable {X Z I : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {p d : X → ℝ} {b a δ : ℝ}

theorem IsUnitDensity.relative_integrable (hp : IsUnitDensity μ p) {f : X → ℝ}
    (h : Integrable f (profileLaw μ p)) : Integrable (fun x => p x*f x) μ := by
  have hi := (integrable_withDensity_iff_integrable_smul' hp.1.ennreal_ofReal
    (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)).mp h
  refine hi.congr ?_
  filter_upwards [hp.2.1] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem IsUnitDensity.integrable_charge (hp : IsUnitDensity μ p) (hδ : 0 < δ)
    (hd : ∀ x, 0 ≤ d x)
    (hi : Integrable (fun x => (d x/p x)^(b/a)) (profileLaw μ p)) :
    Integrable (fun x => momentCharge (p x) δ b a (d x)) μ := by
  refine ((hp.relative_integrable hi).const_mul (δ/δ^(b/a))).congr ?_
  filter_upwards [hp.2.1] with x hx
  rw [momentCharge,div_rpow (div_nonneg (hd x) hx) hδ.le]
  ring

theorem momentCharge_factor_eq {p v w : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    momentCharge p δ b a (v*w) = momentCharge p δ b a v * w^(b/a) := by
  unfold momentCharge
  rw [show v*w/p/δ = v/p/δ*w by ring,mul_rpow (by positivity) hw,← mul_assoc]

theorem IsUnitDensity.integrable_joint_charge [Fintype I] [SFinite ν]
    (hp : IsUnitDensity μ p) {η : ℝ} (hη : 0 < η) {a : I → ℝ}
    {u : I → X → ℝ} {v : I → Z → ℝ} (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i z, 0 ≤ v i z)
    (hi : ∀ i, Integrable (fun x => (u i x/p x)^(b/a i)) (profileLaw μ p))
    (hj : ∀ i, Integrable (fun z => (v i z)^(b/a i)) ν) :
    Integrable (fun w : X × Z => totalCharge (p w.1) η b a (fun i => u i w.1*v i w.2))
      (μ.prod ν) := by
  unfold totalCharge
  refine integrable_finsetSum _ fun i _ => ?_
  let ε := η/(Fintype.card I+1:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hh := hp.integrable_charge he (hu i) (hi i)
  refine (hh.mul_prod (hj i)).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.2.1] with w hw
  exact (momentCharge_factor_eq hw he.le (hu i _) (hv i _)).symm

end NonparametricBayes

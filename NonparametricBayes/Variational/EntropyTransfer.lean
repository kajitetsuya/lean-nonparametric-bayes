/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TwoTangents
public import NonparametricBayes.Contraction.Experiment

/-! # Changing a posterior at a cost in reverse relative entropy
Zhang and Gao, Convergence rates of variational posterior distributions,
arXiv:1712.02519, Theorem 2.1, PDF p. 6. Work with an extended
nonnegative loss. The comparison kernel need not attain a minimum.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace NonparametricBayes

theorem entropy_transfer_scalar_le {r : ℝ≥0∞} (hr : r ≠ ∞) (d : ℝ≥0∞) :
    r*d ≤ ENNReal.ofReal (klFun r.toReal) + expLoss d := by
  by_cases hd : d = ∞
  · simp [hd,expLoss]
  by_cases hz : r = 0
  · simp [hz]
  have hp := ENNReal.toReal_pos hz hr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d.toReal-Real.log r.toReal)) hp.le
  rw [Real.exp_sub,Real.exp_log hp,mul_div_cancel₀ _ hp.ne'] at h
  rw [expLoss,ite_eq_right hd,← ENNReal.ofReal_add (klFun_nonneg hp.le) (Real.exp_pos _).le]
  have hx : r*d = ENNReal.ofReal (r.toReal*d.toReal) := by
    rw [ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal hr,ENNReal.ofReal_toReal hd]
  rw [hx]
  apply ENNReal.ofReal_le_ofReal
  rw [klFun_apply]
  linarith

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Under the usual countability hypothesis the approximation cost is
a measurable random variable, even at singular kernel pairs. -/
theorem kernel_klDiv_measurable [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    (Q R : Kernel X Θ) [IsFiniteKernel Q] [IsFiniteKernel R] :
    Measurable (fun x => klDiv (Q x) (R x)) := by
  classical
  let g := fun x θ => ENNReal.ofReal (klFun (Q.rnDeriv R x θ).toReal)
  have hg : Measurable (Function.uncurry g) :=
    (measurable_klFun.comp (Q.measurable_rnDeriv R).ennreal_toReal).ennreal_ofReal
  have he : (fun x => klDiv (Q x) (R x)) =
      fun x => if Q x ≪ R x then ∫⁻ θ, g x θ ∂R x else ∞ := by
    funext x
    rw [klDiv_eq_lintegral_klFun]
    split_ifs
    · refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := Q) (η := R) (a := x)] with θ hθ
      simp only [g,hθ]
    rfl
  rw [he]
  exact Measurable.ite (Q.measurableSet_absolutelyContinuous R)
    hg.lintegral_kernel_prod_right measurable_const

theorem lintegral_le_klDiv (Q R : Measure Θ) [IsFiniteMeasure Q] [IsFiniteMeasure R]
    {d : Θ → ℝ≥0∞} (hd : Measurable d) :
    (∫⁻ θ, d θ ∂Q) ≤ klDiv Q R + ∫⁻ θ, expLoss (d θ) ∂R := by
  rw [klDiv_eq_lintegral_klFun]
  split_ifs with ha
  · rw [← lintegral_rnDeriv_mul ha hd.aemeasurable,
      ← lintegral_add_right _ (g := fun x => expLoss (d x)) (measurable_expLoss.comp hd)]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top Q R] with θ ht using entropy_transfer_scalar_le ht (d θ)
  simp

theorem kernel_entropy_transfer_le (P : Measure X) (Q R : Kernel X Θ)
    [IsFiniteKernel Q] [IsFiniteKernel R] {d : Θ → ℝ≥0∞} (hd : Measurable d) :
    (∫⁻ x, ∫⁻ θ, d θ ∂Q x ∂P) ≤ (∫⁻ x, klDiv (Q x) (R x) ∂P) +
      ∫⁻ x, ∫⁻ θ, expLoss (d θ) ∂R x ∂P := by
  rw [← lintegral_add_right _ (g := fun x => ∫⁻ θ, expLoss (d θ) ∂R x)
    ((measurable_expLoss.comp hd).lintegral_kernel (κ := R))]
  exact lintegral_mono fun x => lintegral_le_klDiv _ _ hd

theorem variational_oracle_le (P : Measure X) (Q R : Kernel X Θ)
    [IsFiniteKernel Q] [IsFiniteKernel R]
    {d : Θ → ℝ≥0∞} (hd : Measurable d) {B : ℝ≥0∞}
    (hb : (∫⁻ x, ∫⁻ θ, expLoss (d θ) ∂R x ∂P) ≤ B)
    (S : Set (Measure Θ)) (hQ : ∀ᵐ x ∂P, ∀ q ∈ S, klDiv (Q x) (R x) ≤ klDiv q (R x)) :
    (∫⁻ x, ∫⁻ θ, d θ ∂Q x ∂P) ≤
      (⨅ q ∈ S, ∫⁻ x, klDiv q (R x) ∂P) + B := by
  refine (kernel_entropy_transfer_le P Q R hd).trans (add_le_add ?_ hb)
  refine le_iInf fun q => le_iInf fun hq => lintegral_mono_ae ?_
  filter_upwards [hQ] with x hx using hx q hq

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.PriorMass
public import NonparametricBayes.Hellinger.HellingerBridge
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-! # Joint information at fixed design distribution
GV (2017), Lemma 2.7, p. 20. The kernel comparison works on
general measurable spaces under the countability required by
Mathlib's jointly measurable Radon–Nikodym derivative.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    {G : Measure X} [IsFiniteMeasure G]
    {K L : Kernel X Y} [IsFiniteKernel K] [IsFiniteKernel L]

/-- Integrate any nonnegative measurable likelihood functional against
the joint candidate. This identity itself does not require domination. -/
theorem lintegral_compProd_eq_lintegral (G : Measure X) [IsFiniteMeasure G]
    (K L : Kernel X Y) [IsFiniteKernel K] [IsFiniteKernel L]
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f ((G ⊗ₘ K).rnDeriv (G ⊗ₘ L) z) ∂(G ⊗ₘ L)) =
      ∫⁻ x, ∫⁻ y, f ((K x).rnDeriv (L x) y) ∂L x ∂G := by
  have he : (∫⁻ z, f ((G ⊗ₘ K).rnDeriv (G ⊗ₘ L) z) ∂(G ⊗ₘ L)) =
      ∫⁻ z, f (K.rnDeriv L z.1 z.2) ∂(G ⊗ₘ L) := by
    apply lintegral_congr_ae
    filter_upwards [rnDeriv_measure_compProd_right G K L] with z hz
    rw [hz]
  have hm : Measurable (fun z : X × Y => f (K.rnDeriv L z.1 z.2)) :=
    hf.comp (Kernel.measurable_rnDeriv K L)
  rw [he,Measure.lintegral_compProd hm]
  apply lintegral_congr
  intro x
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)] with y hy
  rw [hy]

theorem kl_eq_lintegral_kl (h : ∀ᵐ x ∂G, K x ≪ L x) :
    kl (G ⊗ₘ K) (G ⊗ₘ L) = ∫⁻ x, kl (K x) (L x) ∂G := by
  rw [kl,InformationTheory.klDiv_eq_lintegral_klFun_of_ac
    (Measure.AbsolutelyContinuous.compProd_right h)]
  rw [lintegral_compProd_eq_lintegral G K L (f := fun u =>
    ENNReal.ofReal (InformationTheory.klFun u.toReal)) (by unfold InformationTheory.klFun;fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  exact (InformationTheory.klDiv_eq_lintegral_klFun_of_ac hx).symm

theorem hellingerSq_eq_lintegral_hellingerSq (h : ∀ᵐ x ∂G, K x ≪ L x) :
    hellingerSq (G ⊗ₘ K) (G ⊗ₘ L) = ∫⁻ x, hellingerSq (K x) (L x) ∂G := by
  rw [hellingerSq_eq_lintegral_of_ac (Measure.AbsolutelyContinuous.compProd_right h)]
  rw [lintegral_compProd_eq_lintegral G K L (f := fun u =>
    ENNReal.ofReal ((Real.sqrt u.toReal - 1)^2)) (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  exact (hellingerSq_eq_lintegral_of_ac hx).symm

/-- The joint log likelihood with arbitrary centering has a conditional
second-moment formula. Center at the joint mean only after integration. -/
theorem lintegral_compProd_eq (h : ∀ᵐ x ∂G, K x ≪ L x) (d : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((llr (G ⊗ₘ K) (G ⊗ₘ L) z - d)^2) ∂(G ⊗ₘ K)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((llr (K x) (L x) y - d)^2) ∂K x ∂G := by
  have ha := Measure.AbsolutelyContinuous.compProd_right h
  have he : (∫⁻ z, ENNReal.ofReal ((llr (G ⊗ₘ K) (G ⊗ₘ L) z - d)^2) ∂(G ⊗ₘ K)) =
      ∫⁻ z, ENNReal.ofReal ((Real.log (K.rnDeriv L z.1 z.2).toReal - d)^2) ∂(G ⊗ₘ K) := by
    apply lintegral_congr_ae
    filter_upwards [ha.ae_le (rnDeriv_measure_compProd_right G K L)] with z hz
    unfold llr
    rw [hz]
  have hm : Measurable (fun z : X × Y =>
      ENNReal.ofReal ((Real.log (K.rnDeriv L z.1 z.2).toReal - d)^2)) := by
    exact ((((Kernel.measurable_rnDeriv K L).ennreal_toReal.log).sub
      measurable_const).pow_const (2:ℕ)).ennreal_ofReal
  rw [he,Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [hx.ae_le (Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x))]
    with y hy
  unfold llr
  rw [hy]

end NonparametricBayes

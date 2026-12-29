/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.DominatedMinimax
public import NonparametricBayes.Testing.HullPower
public import NonparametricBayes.Divergence.Affinity

/-! # Convex laws and their density representatives
GV (2017), Corollary D.7 and Proposition D.8, pp. 539–540. Convexity
is imposed on laws, not on specific versions of their derivatives.
-/
@[expose] public section
open MeasureTheory Filter Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {μ P Q : Measure X} [SigmaFinite μ]

theorem riskDensity_ae_eq_riskDensity (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (μ : Measure X) [SigmaFinite μ] (a b : ℝ≥0) :
    riskDensity μ (a • P + b • Q) =ᵐ[μ]
      (a:ℝ) • riskDensity μ P + (b:ℝ) • riskDensity μ Q := by
  filter_upwards [Measure.rnDeriv_add' (a • P) (b • Q) μ,
    Measure.rnDeriv_smul_left' P μ a, Measure.rnDeriv_smul_left' Q μ b,
    Measure.rnDeriv_ne_top (a • P) μ,Measure.rnDeriv_ne_top (b • Q) μ] with x he hp hq ha hb
  rw [riskDensity,he,Pi.add_apply,ENNReal.toReal_add ha hb,hp,hq]
  simp only [riskDensity,Pi.add_apply,Pi.smul_apply,ENNReal.smul_def,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]

theorem exists_riskDensity_hull_of_convex {S : Set (Measure X)}
    (hf : ∀ Q ∈ S, IsFiniteMeasure Q) (hc : Convex ℝ≥0 S)
    {f : X → ℝ} (h : f ∈ convexHull ℝ (riskDensity μ '' S)) :
    ∃ Q ∈ S, f =ᵐ[μ] riskDensity μ Q := by
  suffices convexHull ℝ (riskDensity μ '' S) ⊆ {g | ∃ R ∈ S, g =ᵐ[μ] riskDensity μ R} from this h
  apply convexHull_min
  · rintro _ ⟨R,hR,rfl⟩
    exact ⟨R,hR,EventuallyEq.rfl⟩
  rintro g ⟨A,hA,he⟩ k ⟨B,hB,hh⟩ a b ha hb hab
  have := hf A hA
  have := hf B hB
  let c : ℝ≥0 := ⟨a,ha⟩
  let d : ℝ≥0 := ⟨b,hb⟩
  have hcd : c + d = 1 := NNReal.eq hab
  refine ⟨_,hc hA hB (bot_le : (0:ℝ≥0) ≤ c) (bot_le : (0:ℝ≥0) ≤ d) hcd,?_⟩
  refine EventuallyEq.trans ?_ (riskDensity_ae_eq_riskDensity A B μ c d).symm
  filter_upwards [he,hh] with x hx hy
  simp only [Pi.add_apply,Pi.smul_apply,hx,hy]
  rfl

theorem powerIntegral_eq_ofReal_affinity [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : P ≪ μ) (hq : Q ≪ μ) :
    powerIntegral μ (riskDensity μ P) (riskDensity μ Q) (1/2) (1/2) =
      ENNReal.ofReal (affinity P Q) := by
  have ht := hellingerSq_add_affinity hp hq
  have hfin : (∫⁻ x, affinityDensity P Q μ x ∂μ) ≠ ∞ := by
    intro h
    rw [h,ENNReal.mul_top (by norm_num : (2:ℝ≥0∞) ≠ 0),add_top] at ht
    exact (by norm_num : (2:ℝ≥0∞) ≠ ∞) ht.symm
  rw [affinity_eq hp hq,ENNReal.ofReal_toReal hfin,powerIntegral]
  refine lintegral_congr fun x => ?_
  simp only [riskDensity,affinityDensity,← Real.sqrt_eq_rpow,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem convex_half_power_le [IsProbabilityMeasure P]
    (hp : P ≪ μ) {S : Set (Measure X)} (hc : Convex ℝ≥0 S)
    (hf : ∀ Q ∈ S, IsProbabilityMeasure Q) (hq : ∀ Q ∈ S, Q ≪ μ)
    {d : ℝ} (hd : ∀ Q ∈ S, d ≤ (hellingerSq P Q).toReal)
    {f : X → ℝ} (h : f ∈ convexHull ℝ (riskDensity μ '' S)) :
    powerIntegral μ (riskDensity μ P) f (1/2) (1/2) ≤ ENNReal.ofReal (exp (-(d/2))) := by
  have hi : ∀ Q ∈ S, IsFiniteMeasure Q := fun Q hQ => by have := hf Q hQ; infer_instance
  obtain ⟨Q,hQ,he⟩ := exists_riskDensity_hull_of_convex hi hc h
  have := hf Q hQ
  have hh : powerIntegral μ (riskDensity μ P) f (1/2) (1/2) =
      powerIntegral μ (riskDensity μ P) (riskDensity μ Q) (1/2) (1/2) := by
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    simp only [hx]
  rw [hh,powerIntegral_eq_ofReal_affinity hp (hq Q hQ)]
  apply ENNReal.ofReal_le_ofReal
  unfold affinity
  linarith [hd Q hQ,Real.add_one_le_exp (-(d/2))]

end NonparametricBayes

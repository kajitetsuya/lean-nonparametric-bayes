/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

/-! # Independent multiplicative perturbation of a nonnegative statistic
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. A conditional L¹ transport inequality on arbitrary product spaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

variable {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V]
    {P : Measure A} {Q : Measure B} {R : Measure V}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem integrable_prod_and_abs_le {F : (A × B) × V → ℝ} {g : B → ℝ} {h : A × V → ℝ}
    {k : V → ℝ} (hf : Measurable F) (hg : Integrable g Q) (hg₀ : ∀ b, 0 ≤ g b)
    (hk : Integrable k R)
    (hh : ∀ᵐ v ∂R, Integrable (fun a => h (a,v)) P ∧ (∫ a, h (a,v) ∂P) ≤ k v)
    (hd : ∀ᵐ z ∂(P.prod Q).prod R, |F z - g z.1.2| ≤ h (z.1.1,z.2)*g z.1.2)
    (hm : Measurable h) (hg' : Measurable g) :
    Integrable F ((P.prod Q).prod R) ∧
      |(∫ z, F z ∂(P.prod Q).prod R) - ∫ b, g b ∂Q| ≤
        (∫ v, k v ∂R)*(∫ b, g b ∂Q) := by
  let W := fun z : (A × B) × V => h (z.1.1,z.2)*g z.1.2
  have hw : Measurable W := (hm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hg'.comp measurable_fst.snd)
  have hw₀ : 0 ≤ᵐ[(P.prod Q).prod R] W :=
    hd.mono fun z hz => (abs_nonneg _).trans hz
  have hsec : ∀ᵐ v ∂R, Integrable (fun z => W (z,v)) (P.prod Q) ∧
      (∫ z, ‖W (z,v)‖ ∂P.prod Q) ≤ k v * (∫ b, g b ∂Q) := by
    filter_upwards [hh,Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hw₀)] with v hv hp
    refine ⟨hv.1.mul_prod hg,?_⟩
    have e : (∫ z, ‖W (z,v)‖ ∂P.prod Q) = ∫ z, W (z,v) ∂P.prod Q :=
      integral_congr_ae (hp.mono fun z hz => Real.norm_of_nonneg hz)
    rw [e]
    exact (integral_prod_mul (μ := P) (ν := Q) (fun a => h (a,v)) g).trans_le
      (mul_le_mul_of_nonneg_right hv.2 (integral_nonneg hg₀))
  have hi : Integrable W ((P.prod Q).prod R) := by
    refine (integrable_prod_iff' hw.aestronglyMeasurable).mpr ⟨hsec.mono fun _ h' => h'.1,
      (hk.mul_const (∫ b, g b ∂Q)).mono' hw.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [hsec] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hv.2
  have hj : Integrable (fun z : (A × B) × V => g z.1.2) ((P.prod Q).prod R) :=
    (hg.comp_snd P).comp_fst R
  have hd' : Integrable (fun z => F z - g z.1.2) ((P.prod Q).prod R) :=
    hi.mono' (hf.aestronglyMeasurable.sub hj.aestronglyMeasurable)
      (hd.mono fun _ h' => by rw [Real.norm_eq_abs];exact h')
  have hfi : Integrable F ((P.prod Q).prod R) := by
    exact (hd'.add hj).congr (ae_of_all _ fun z => sub_add_cancel _ _)
  have he : (∫ z : (A × B) × V, g z.1.2 ∂(P.prod Q).prod R) = ∫ b, g b ∂Q := by
    rw [integral_prod _ hj]
    simp only [integral_const,probReal_univ,one_smul]
    rw [integral_prod _ (hg.comp_snd P)]
    simp
  refine ⟨hfi,?_⟩
  conv_lhs => rw [← he,← integral_sub hfi hj]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hd'.abs hi hd).trans ?_)
  rw [← integral_mul_const,integral_prod_symm _ hi]
  apply integral_mono_ae hi.integral_prod_right (hk.mul_const _)
  filter_upwards [hsec] with v hv
  exact (integral_mono hv.1 hv.1.norm fun _ => Real.le_norm_self _).trans hv.2

end NonparametricBayes.LaplaceTransform

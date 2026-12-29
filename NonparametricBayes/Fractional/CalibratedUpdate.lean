/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TwoTangents
public import NonparametricBayes.Fractional.SignedTransfer
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Expected loss of an exponentially calibrated update
GV (2017), proof of Theorem 8.43, pp. 227–228. The weights need
not be likelihoods. Each comparator only has to furnish its own
integrable logarithm under the sampling law.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
    {w : X → Θ → ℝ≥0∞} {D : Θ → ℝ≥0∞} {W : Set Θ}

theorem normalized_mass_le (P : Measure X) [IsProbabilityMeasure P]
    (π : Measure Θ) [IsProbabilityMeasure π] (hw : Measurable (Function.uncurry w))
    (W : Set Θ) :
    (∫⁻ θ in W, ∫⁻ x, w x θ / (∫⁻ η, w x η ∂π) ∂P ∂π) ≤ 1 := by
  have hz : Measurable (fun x => ∫⁻ η, w x η ∂π) := hw.lintegral_prod_right
  have hm : Measurable (Function.uncurry (fun x θ => w x θ / ∫⁻ η, w x η ∂π)) :=
    hw.div (hz.comp measurable_fst)
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono (g := fun _ => 1) ?_).trans (by simp)
  intro x
  have hi : Measurable (w x) := hw.comp measurable_prodMk_left
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hi]
  exact ENNReal.mul_inv_le_one _

theorem ae_calibrated_good_mem_Ioo (hw : Measurable (Function.uncurry w))
    (hW : MeasurableSet W) (hp : 0 < π W)
    (hpos : ∀ θ ∈ W, ∀ᵐ x ∂P, 0 < w x θ)
    (hcal : (∫⁻ x, ∫⁻ θ, w x θ * expLoss (D θ) ∂π ∂P) ≤ 1) :
    ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hf : (∫⁻ x, ∫⁻ θ, w x θ ∂π ∂P) < ∞ := by
    refine lt_of_le_of_lt ?_ (hcal.trans_lt ENNReal.one_lt_top)
    exact lintegral_mono fun x => lintegral_mono fun θ =>
      le_mul_of_one_le_right zero_le (one_le_expLoss _)
  have he : ∀ᵐ x ∂P, ∀ᵐ θ ∂π.restrict W, 0 < w x θ := by
    apply (Measure.ae_ae_comm (p := fun x θ => 0 < w x θ)
      (measurableSet_lt measurable_const hw)).mpr
    filter_upwards [ae_restrict_mem hW] with θ hθ using hpos θ hθ
  filter_upwards [he,ae_lt_top (hw.lintegral_prod_right (ν := π)) hf.ne] with x hx ht
  refine ⟨lt_of_le_of_ne zero_le ?_,ht⟩
  intro hz
  have hi : Measurable (w x) := hw.comp measurable_prodMk_left
  have h0 := (lintegral_eq_zero_iff hi).mp hz.symm
  have : NeZero (π.restrict W) := by
    refine ⟨fun h => hp.ne' ?_⟩
    simpa using congrArg (fun ν : Measure Θ => ν univ) h
  obtain ⟨θ,hθ,hθ'⟩ := (hx.and (ae_restrict_of_ae h0)).exists
  exact hθ.ne' hθ'

theorem expected_calibrated_update_le (hw : Measurable (Function.uncurry w))
    (hd : Measurable D) (F : Kernel X Θ) [IsMarkovKernel F]
    (hW : MeasurableSet W) (hp : 0 < π W) {t : ℝ} (ht : 0 ≤ t)
    (hcomp : ∀ θ ∈ W, ∃ f : X → ℝ, Integrable f P ∧ (∫ x, f x ∂P) ≤ t ∧
      ∀ᵐ x ∂P, w x θ = ENNReal.ofReal (Real.exp (-f x)))
    (hcal : (∫⁻ x, ∫⁻ θ, w x θ * expLoss (D θ) ∂π ∂P) ≤ 1) :
    (∫⁻ x, ∫⁻ θ, D θ ∂updateKernel π w hw F x ∂P) ≤
      ENNReal.ofReal (-Real.log (π W).toReal) + ENNReal.ofReal t := by
  let z := fun x => ∫⁻ η, w x η ∂π
  let C := fun x => ∫⁻ θ, w x θ * expLoss (D θ) ∂π
  let E := ∫⁻ x, ∫⁻ θ, D θ ∂updateKernel π w hw F x ∂P
  let B := ENNReal.ofReal (-Real.log (π W).toReal) + ENNReal.ofReal t
  have hz : Measurable z := hw.lintegral_prod_right
  have hc : Measurable C :=
    (hw.mul ((measurable_expLoss.comp hd).comp measurable_snd)).lintegral_prod_right
  have hg := ae_calibrated_good_mem_Ioo hw hW hp (P := P) (D := D) (fun θ hθ => by
    obtain ⟨f,_,_,hf⟩ := hcomp θ hθ
    filter_upwards [hf] with x hx
    rw [hx]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hcal
  have hθ (θ) (hh : θ ∈ W) : E + 1 ≤ B + π W * ∫⁻ x, w x θ / z x ∂P := by
    obtain ⟨f,hf,hu,he⟩ := hcomp θ hh
    have hm : Measurable (fun x => w x θ / z x) :=
      (hw.comp measurable_prodMk_right).div hz
    refine signed_transfer_le hf ht hu hc hm hcal ?_
    filter_upwards [he,hg] with x hx hzx
    rw [hx]
    exact lintegral_weightedUpdate_le (F := F x) (hw.comp measurable_prodMk_left) hd hzx hp
        prob_le_one (f x)
  have hs : (∫⁻ _θ in W, E + 1 ∂π) ≤
      ∫⁻ θ in W, B + π W * (∫⁻ x, w x θ / z x ∂P) ∂π := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hW] with θ h using hθ θ h
  rw [setLIntegral_const,lintegral_add_left measurable_const,setLIntegral_const,
    lintegral_const_mul' _ _ (measure_ne_top _ _),add_mul,one_mul] at hs
  have hh := (mul_le_mul' (le_refl (π W)) (normalized_mass_le P π hw W)).trans_eq (mul_one _)
  exact (ENNReal.mul_le_mul_iff_left hp.ne' (measure_ne_top _ _)).mp
    (ENNReal.le_of_add_le_add_right (measure_ne_top _ _) (hs.trans (add_le_add le_rfl hh)))

end NonparametricBayes

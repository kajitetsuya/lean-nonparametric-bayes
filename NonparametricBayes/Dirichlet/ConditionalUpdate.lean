/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Bayes
public import NonparametricBayes.Posterior.Sequential

/-! # A full conditional after reweighting a joint law
GV (2017), Theorem 5.3, pp. 104–105. The weight for the other
coordinates is arbitrary, and the conditional reference kernel may
depend on them. Disintegration is an equality of measures.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : Kernel Y X} [IsMarkovKernel K]

def conditionalUpdate (K : Kernel Y X) [IsMarkovKernel K] {w : X → ℝ≥0∞}
    (hw : Measurable w) : Kernel Y X where
  toFun y := weightedUpdate (K y) w (K y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hz : Measurable (fun y => ∫⁻ x, w x ∂K y) := hw.lintegral_kernel
    have hu : Measurable (fun y => ∫⁻ x in s, w x ∂K y) := by
      simp_rw [← lintegral_indicator hs]
      exact (hw.indicator hs).lintegral_kernel
    simp only [weightedUpdate,apply_ite (fun m : Measure X => m s),smul_apply,withDensity_apply _ hs,
      smul_eq_mul]
    exact Measurable.ite (hz measurableSet_Ioo) (hz.inv.mul hu) (K.measurable_coe hs)

instance isMarkovKernel_conditionalUpdate (K : Kernel Y X) [IsMarkovKernel K] {w : X → ℝ≥0∞}
    (hw : Measurable w) : IsMarkovKernel (conditionalUpdate K hw) where
  isProbabilityMeasure y := by change IsProbabilityMeasure (weightedUpdate (K y) w (K y));infer_instance

theorem compProd_fst_withDensity_eq_withDensity_compProd {v : Y → ℝ≥0∞} {w : X → ℝ≥0∞}
    (hv : Measurable v) (hw : Measurable w)
    (hf : (∫⁻ z, v z.1 * w z.2 ∂(μ ⊗ₘ K)) < ∞) :
    let J := (μ ⊗ₘ K).withDensity (fun z => v z.1 * w z.2)
    J.fst ⊗ₘ conditionalUpdate K hw = J := by
  intro J
  have hm : Measurable (fun z : Y × X => v z.1 * w z.2) :=
    (hv.comp measurable_fst).mul (hw.comp measurable_snd)
  let e := fun y => ∫⁻ x, w x ∂K y
  have he : Measurable e := hw.lintegral_kernel
  have hj : J.fst = μ.withDensity (fun y => v y * e y) := by
    ext s hs
    rw [Measure.fst_apply hs, show Prod.fst ⁻¹' s = s ×ˢ (univ : Set X) by ext;simp]
    unfold J
    rw [withDensity_apply _ (hs.prod MeasurableSet.univ),Measure.setLIntegral_compProd hm hs MeasurableSet.univ,
      withDensity_apply _ hs]
    simp only [setLIntegral_univ,lintegral_const_mul _ hw,e]
  have hz : ∀ᵐ y ∂μ, v y * e y < ∞ := by
    apply ae_lt_top (hv.mul he)
    rw [Measure.lintegral_compProd hm] at hf
    simp only [lintegral_const_mul _ hw] at hf
    exact hf.ne
  have hJ : IsFiniteMeasure J := ⟨by
    unfold J
    rwa [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]⟩
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,hj,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (f := fun y => v y * e y) (hv.mul he) ((conditionalUpdate K hw).measurable_coe ht) hs]
  unfold J
  rw [withDensity_apply _ (hs.prod ht),Measure.setLIntegral_compProd hm hs ht]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hz] with y hy
  change v y * e y * weightedUpdate (K y) w (K y) t = ∫⁻ x in t, v y * w x ∂K y
  rw [lintegral_const_mul _ hw,mul_assoc]
  by_cases h : v y = 0
  · rw [h,zero_mul,zero_mul]
  have hx : e y < ∞ := by
    by_contra! htop
    rw [top_unique htop,ENNReal.mul_top h] at hy
    exact (lt_irrefl _ hy)
  exact congrArg (v y * ·) (evidence_mul_update_eq (F := K y) ht hx)

end NonparametricBayes

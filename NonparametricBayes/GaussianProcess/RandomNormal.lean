/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.KernelInformation
public import NonparametricBayes.GaussianProcess.NormalProduct

/-! # Conditional Gaussian laws over an arbitrary design
GV (2017), Lemma 2.7, p. 20. The design can be nonatomic, the
mean functions unbounded, and the variances design dependent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X]

def normalKernel {f : X → ℝ} {v : X → ℝ≥0} (hf : Measurable f) (hv : Measurable v) :
    Kernel X ℝ where
  toFun x := gaussianReal (f x) (v x)
  measurable' := measurable_gaussianReal.comp (hf.prodMk hv)

instance isMarkovKernel_normalKernel {f : X → ℝ} {v : X → ℝ≥0} (hf : Measurable f)
    (hv : Measurable v) :
    IsMarkovKernel (normalKernel hf hv) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩

variable {f g : X → ℝ} {v w : X → ℝ≥0} {G : Measure X} [IsProbabilityMeasure G]
    (hf : Measurable f) (hg : Measurable g) (hv : Measurable v) (hw : Measurable w)
    (hp : ∀ᵐ x ∂G, v x ≠ 0) (hq : ∀ᵐ x ∂G, w x ≠ 0)
include hp hq

theorem kl_eq :
    kl (G ⊗ₘ normalKernel hf hv) (G ⊗ₘ normalKernel hg hw) =
      ∫⁻ x, ENNReal.ofReal (normalKL (f x) (g x) (v x) (w x)) ∂G := by
  have ha : ∀ᵐ x ∂G, normalKernel hf hv x ≪ normalKernel hg hw x := by
    filter_upwards [hp,hq] with x hx hy
    exact absolutelyContinuous_gaussianReal _ _ hx hy
  rw [kl_eq_lintegral_kl ha]
  refine lintegral_congr_ae ?_
  filter_upwards [hp,hq] with x hx hy
  obtain ⟨h,hk,_⟩ := exists_toReal_kl_eq_normalKL (f x) (g x) hx hy
  rw [← hk,ENNReal.ofReal_toReal h.ne]
  rfl

theorem hellingerSq_eq :
    hellingerSq (G ⊗ₘ normalKernel hf hv) (G ⊗ₘ normalKernel hg hw) =
      ∫⁻ x, ENNReal.ofReal (2-2*normalOverlap (f x) (g x) (v x) (w x)) ∂G := by
  have ha : ∀ᵐ x ∂G, normalKernel hf hv x ≪ normalKernel hg hw x := by
    filter_upwards [hp,hq] with x hx hy
    exact absolutelyContinuous_gaussianReal _ _ hx hy
  rw [hellingerSq_eq_lintegral_hellingerSq ha]
  apply lintegral_congr_ae
  filter_upwards [hp,hq] with x hx hy
  let H := hellingerSq (gaussianReal (f x) (v x)) (gaussianReal (g x) (w x))
  have hn : H ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  have he := affinity_eq_normalOverlap (f x) (g x) hx hy
  change 1-H.toReal/2 = _ at he
  rw [show 2-2*normalOverlap (f x) (g x) (v x) (w x) = H.toReal by linarith,
    ENNReal.ofReal_toReal hn]
  rfl

theorem joint_normal_variance_eq
    (h : FiniteKL (G ⊗ₘ normalKernel hf hv) (G ⊗ₘ normalKernel hg hw)) :
    let d := (kl (G ⊗ₘ normalKernel hf hv) (G ⊗ₘ normalKernel hg hw)).toReal
    centeredLogMoment (G ⊗ₘ normalKernel hf hv) (G ⊗ₘ normalKernel hg hw) 2 h =
      ∫⁻ x, ENNReal.ofReal ((normalKL (f x) (g x) (v x) (w x)-d)^2 +
        normalVariance (f x) (g x) (v x) (w x)) ∂G := by
  intro d
  have ha : ∀ᵐ x ∂G, normalKernel hf hv x ≪ normalKernel hg hw x := by
    filter_upwards [hp,hq] with x hx hy
    exact absolutelyContinuous_gaussianReal _ _ hx hy
  simp only [centeredLogMoment,Real.rpow_two,sq_abs]
  rw [lintegral_compProd_eq ha]
  apply lintegral_congr_ae
  filter_upwards [hp,hq] with x hx hy
  obtain ⟨hi,he⟩ := normal_second_ratio (f x) (g x) d hx hy
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun _ => sq_nonneg _)).symm.trans (congrArg ENNReal.ofReal he)

end NonparametricBayes

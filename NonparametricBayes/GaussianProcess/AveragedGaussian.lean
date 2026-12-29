/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TotalLaw

/-! # The averaged coordinate law for each fixed design
Rosa, arXiv:2512.20503v1, Theorem 1. Compute the exact variance contribution from the
response noise in addition to the posterior variance. Zero counts
are allowed without a special definition of the update.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis
attribute [local instance] isMarkovKernel_grouped isMarkovKernel_noises isMarkovKernel_mixture

theorem integrate_normals_eq {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {g : X → ℝ} (hg : Measurable g)
    {a b : ℝ≥0} (hs : P.map g = gaussianReal 0 a) {S : Set ℝ} (hm : MeasurableSet S) :
    (∫⁻ y, gaussianReal (g y) b S ∂P) = gaussianReal 0 (a+b) S := by
  have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := a) (v₂ := b)
  rw [zero_add,← hs] at h
  rw [← h,Measure.conv,Measure.map_apply (by fun_prop) hm,
    Measure.prod_apply ((show Measurable (fun z : ℝ × ℝ => z.1+z.2) by fun_prop) hm)]
  have hf : Measurable (fun x : ℝ => gaussianReal x b S) :=
    (normalKernel (measurable_id (α := ℝ)) (measurable_const (a := b))).measurable_coe hm
  refine (lintegral_map hf hg).symm.trans ?_
  apply lintegral_congr
  intro z
  have he := gaussianReal_map_const_add (μ := 0) (v := b) z
  rw [zero_add] at he
  rw [← he,Measure.map_apply (by fun_prop) hm]
  rfl

variable {n : ℕ} {V : ℝ} {r : ℕ → ℝ}

theorem map_grouped_eq_gaussianReal_posteriorMean (x y : Draw n) (j : ℕ) :
    (grouped n V (x,y)).map (fun u => u j) = gaussianReal
      (posteriorMean V (scale j) (hits (cell j) x) (total x y j))
      (posteriorVariance V (scale j) (hits (cell j) x)) := by
  change (fitted V scale (fun l => hits (cell l) x) (total x y)).map (fun u => u j) = _
  rw [fitted,Measure.infinitePi_map_eval]

theorem map_mixture_eq_gaussianReal_zero (hr : ∀ j, 0 ≤ r j) (x : Draw n) (j : ℕ) :
    let c := hits (cell j) x
    (mixture n V r x).map (fun u => u j) =
      gaussianReal 0 ((c*r j/(c+V*scale j)^2).toNNReal + posteriorVariance V (scale j) c) := by
  intro c
  ext S hS
  have ha : MeasurableSet ((fun u : Values => u j) ⁻¹' S) := (measurable_pi_apply j) hS
  rw [Measure.map_apply (show Measurable (fun u : Values => u j) from measurable_pi_apply j) hS,mixture,Kernel.comp_apply' _ _ _ ha,
    Kernel.prod_apply,Kernel.id_apply,lintegral_prod _ ((grouped n V).measurable_coe ha).aemeasurable,
    lintegral_dirac]
  have hm : Measurable (fun y => posteriorMean V (scale j) c (total x y j)) := by
    have ht : Measurable (fun y => total x y j) :=
      (total_measurable j).comp (show Measurable (Prod.mk x : Draw n → Data n) from measurable_prodMk_left)
    unfold posteriorMean
    fun_prop
  refine Eq.trans (lintegral_congr ?_)
      (integrate_normals_eq hm (map_posteriorMean_eq_gaussianReal_zero x j r hr V) hS)
  intro y
  unfold c
  rw [← map_grouped_eq_gaussianReal_posteriorMean,
      Measure.map_apply (show Measurable (fun u : Values => u j) from measurable_pi_apply j) hS]

theorem averaged_mixture {m : ℕ} (hv : 0 < V) (hr : ∀ j, 0 ≤ r j) :
    Averaged m V r (mixture (m^4) V r) := by
  intro i
  refine ae_of_all _ fun x _ => ?_
  let j := block m i
  let c := hits (cell j) x
  have hc := hits_nonneg x j
  refine ⟨_,?_,map_mixture_eq_gaussianReal_zero hr x j⟩
  rw [NNReal.coe_add,posteriorVariance,Real.coe_toNNReal _ (by have := hr j;positivity),
    Real.coe_toNNReal _ (by have := scale_pos j;positivity),dispersion,add_comm]

end NonparametricBayes.RidgeRegression

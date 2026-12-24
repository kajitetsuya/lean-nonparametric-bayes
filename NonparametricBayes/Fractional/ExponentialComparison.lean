/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.SoftWitness

/-! # Finite-sample expected posterior exponential moments
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1 and 3, PDF pp. 6–8. A pairwise comparison
replaces joint model testing. The sampling probability is external
and the log weights may be data-dependent scores.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {M : Measure Θ} [IsProbabilityMeasure M] {P : Measure X} [IsProbabilityMeasure P]
  {a b : X → Θ → ℝ≥0∞}

theorem product_comparison (ha : Measurable (Function.uncurry a))
    (hb : Measurable (Function.uncurry b))
    (h : ∀ u v, (∫⁻ x, a x u*b x v ∂P) ≤ 1) :
    (∫⁻ x, (∫⁻ u, a x u ∂M) * (∫⁻ v, b x v ∂M) ∂P) ≤ 1 := by
  let g := fun x => ∫⁻ v, b x v ∂M
  have hg : Measurable g := hb.lintegral_prod_right
  have hm : Measurable (Function.uncurry (fun x u => a x u * g x)) :=
    ha.mul (hg.comp measurable_fst)
  have he (x) : (∫⁻ u, a x u ∂M)*g x = ∫⁻ u, a x u*g x ∂M :=
    (lintegral_mul_const _ (show Measurable (a x) from ha.comp measurable_prodMk_left)).symm
  change (∫⁻ x, (∫⁻ u, a x u ∂M)*g x ∂P) ≤ 1
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine le_trans (b := ∫⁻ _u, (1:ℝ≥0∞) ∂M) (lintegral_mono fun u => ?_) (by simp)
  have hu : Measurable fun x => a x u := ha.comp measurable_prodMk_right
  have hv : Measurable (Function.uncurry (fun x v => a x u*b x v)) :=
    (hu.comp measurable_fst).mul hb
  have hi (x) : a x u*g x = ∫⁻ v, a x u*b x v ∂M :=
    (lintegral_const_mul _ (show Measurable (b x) from hb.comp measurable_prodMk_left)).symm
  simp_rw [hi]
  rw [lintegral_lintegral_swap hv.aemeasurable]
  exact (lintegral_mono (h u)).trans (by simp)

theorem exponential_comparison {w : X → Θ → ℝ} (hw : Measurable (Function.uncurry w))
    {D G : Θ → ℝ} (hd : Measurable D) (hg : Measurable G)
    (hz : ∀ x, (∫⁻ u, e (w x u) ∂M) ∈ Ioo 0 ∞)
    (h : ∀ u v, (∫⁻ x, e ((-2*D u-w x u)+(w x v+G v)) ∂P) ≤ 1)
    (F : X → Measure Θ) :
    reserve M D ^ 2 *
      (∫⁻ x, ∫⁻ v, e (G v) ∂weightedUpdate M (fun u => e (w x u)) (F x) ∂P) ≤ 1 := by
  have hm : Measurable (fun x => ∫⁻ v, e (G v) ∂weightedUpdate M (fun u => e (w x u)) (F x)) := by
    have he (x) : (∫⁻ v, e (G v) ∂weightedUpdate M (fun u => e (w x u)) (F x)) =
        (∫⁻ u, e (w x u) ∂M)⁻¹ * (∫⁻ v, e (w x v)*e (G v) ∂M) := by
      have hu : Measurable (fun u => e (w x u)) := e_measurable.comp (hw.comp measurable_prodMk_left)
      have hv : Measurable (fun v => e (G v)) := e_measurable.comp hg
      rw [weightedUpdate,ite_eq_left (hz x),lintegral_smul_measure,smul_eq_mul,
        lintegral_withDensity_eq_lintegral_mul M hu hv];rfl
    simp_rw [he]
    have hu : Measurable (Function.uncurry (fun x u => e (w x u))) := e_measurable.comp hw
    have hv : Measurable (Function.uncurry (fun x v => e (w x v)*e (G v))) :=
      hu.mul ((e_measurable.comp hg).comp measurable_snd)
    exact hu.lintegral_prod_right.inv.mul hv.lintegral_prod_right
  let a := fun x u => e (-2*D u-w x u)
  let b := fun x v => e (w x v+G v)
  have ha : Measurable (Function.uncurry a) :=
    e_measurable.comp ((measurable_const.mul (hd.comp measurable_snd)).sub hw)
  have hb : Measurable (Function.uncurry b) := e_measurable.comp (hw.add (hg.comp measurable_snd))
  rw [← lintegral_const_mul _ hm]
  refine le_trans (lintegral_mono (fun x => reserve_update M (w := w x)
    (hw.comp measurable_prodMk_left) hd hg (hz x) (F x))) (product_comparison ha hb ?_)
  intro u v
  simpa only [a,b,← e_add] using h u v

end NonparametricBayes.TemperedPosterior

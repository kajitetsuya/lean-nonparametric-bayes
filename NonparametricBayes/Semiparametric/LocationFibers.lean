/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RightCenter
public import NonparametricBayes.Semiparametric.FiberTransport

/-! # Singleton fibers and the true conditional law
GV (2017), Theorems 12.8–9, pp. 371–376. The defective centering survives global prior regularity and zero transport error.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

theorem prior_regular :
    prior = volume.withDensity (fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y)) ∧
      Continuous (gaussianPDFReal 0 1) ∧ ∀ y, 0 < gaussianPDFReal 0 1 y := by
  refine ⟨gaussianReal_of_var_ne_zero _ one_ne_zero,?_,fun y => gaussianPDFReal_pos _ _ _ one_ne_zero⟩
  unfold gaussianPDFReal
  fun_prop

theorem gaussianObservation_eq_withDensity_volume {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    gaussianObservation (var s 1) θ =
      volume.withDensity (fun y => ENNReal.ofReal (gaussianPDFReal θ (var s 1) y)) :=
  gaussianReal_of_var_ne_zero _ (var_pos hs one_pos).ne'

theorem map_eq_compProd_id (P : Measure ℝ) [IsProbabilityMeasure P] :
    P.map (fun θ => (θ,θ)) = P ⊗ₘ (Kernel.id : Kernel ℝ ℝ) :=
  (Measure.compProd_id).symm

theorem singleton_transport (θ : ℝ) :
    Transport (Measure.dirac θ) {θ} (fun _ => 0) (Measure.dirac (0:ℝ)) {0} 0 := by
  have he : ((Measure.dirac θ).restrict {θ}).map (fun _ => (0:ℝ)) = Measure.dirac 0 := by
    simp
  unfold Transport
  rw [he]
  simp [tilt]

theorem on_window_eq {s θ : ℝ} (h : θ ∈ window s) :
    {t ∈ window s | id t = θ} = {θ} ∧
      (fun _ : ℝ => (0:ℝ)) '' {t ∈ window s | id t = θ} = {0} ∧
      InjOn (fun _ : ℝ => (0:ℝ)) {t ∈ window s | id t = θ} := by
  have he : {t ∈ window s | id t = θ} = {θ} := by ext t;simp; rintro rfl;exact h
  rw [he,image_singleton]
  exact ⟨rfl,rfl,injOn_singleton _ _⟩

theorem window_comparison {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ∀ θ ∈ window s,
      log (gaussianPDFReal θ (var s 1) y / gaussianPDFReal 0 (var s 1) y) =
        quadratic 0 s 1 (s*y) θ ∧
      Transport (Measure.dirac θ) {θ} (fun _ => 0) (Measure.dirac (0:ℝ)) {0} 0 ∧
      ((Kernel.id : Kernel ℝ ℝ) 0) ((fun _ : ℝ => (0:ℝ)) '' {t ∈ window s | id t = θ}) = 1 := by
  intro θ h
  rw [(on_window_eq h).2.1,Kernel.id_apply]
  exact ⟨exact_expansion_eq hs _ _,singleton_transport θ,by simp⟩

end NonparametricBayes.LocalAsymptoticNormality

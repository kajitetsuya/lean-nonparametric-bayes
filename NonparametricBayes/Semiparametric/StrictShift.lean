/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalSlices
public import NonparametricBayes.Semiparametric.ScoreContrast
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! # Prior transport for the strict semiparametric shift
GV (2017), Theorem 12.9, pp. 375–376. The sign is positive in the nuisance component. The change of density is evaluated on the image of the retained set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nuisance parameter `x` shifted by `t - θ` in the direction `b`. -/
def plus (θ : ℝ) (b : E) (t : ℝ) (x : E) := x+(t-θ) • b

theorem sub_smul_one_eq_plus (θ t : ℝ) (b x : E) :
    (t,x) - (t-θ) • ((1:ℝ),-b) = (θ,plus θ b t x) := by
  apply Prod.ext <;> simp [plus]

variable [MeasurableSpace E] [MeasurableAdd₂ E] {M : Measure E} {S : Set E}
    {θ s t : ℝ} {b : E} {A : Set ℝ}

theorem measurableSet_image_plus (hs : MeasurableSet S) (θ z : ℝ) (b : E) :
    MeasurableSet (plus θ b z '' S) :=
  (MeasurableEquiv.addRight ((z-θ) • b)).measurableSet_image.mpr hs

theorem shift_transport (hS : MeasurableSet S) {d : E → ℝ≥0∞} {z c : ℝ}
    (hl : M.map (plus θ b z) = M.withDensity d)
    (hd : ∀ᵐ y ∂M.restrict (plus θ b z '' S), tilt (-c) ≤ d y ∧ d y ≤ tilt c) :
    Transport M S (plus θ b z) M (plus θ b z '' S) c := by
  have hi : Function.Injective (plus θ b z) := fun _ _ h => add_right_cancel h
  have he : S =ᵐ[M] plus θ b z ⁻¹' (plus θ b z '' S) :=
    .of_forall fun x => by rw [hi.preimage_image S]
  exact Transport.of_full (measurable_id.add measurable_const)
    (measurableSet_image_plus hS _ _ _) hl he hd

theorem uniformTransport_const_real (hS : MeasurableSet S)
    (h : ∀ z ∈ A, ∃ d : E → ℝ≥0∞, M.map (plus θ b z) = M.withDensity d ∧
      ∀ᵐ y ∂M.restrict (plus θ b z '' S), tilt (-(t*weight θ s z)) ≤ d y ∧
        d y ≤ tilt (t*weight θ s z)) :
    UniformTransport (Kernel.const ℝ M) (univ ×ˢ S) (plus θ b) M
      (fun z => plus θ b z '' S) A θ s t := by
  intro z hz
  obtain ⟨d,hl,hd⟩ := h z hz
  have hu : Prod.mk z ⁻¹' (univ ×ˢ S) = S := by ext;simp
  rw [Kernel.const_apply,hu]
  exact ⟨measurable_id.add measurable_const,shift_transport hS hl hd⟩

/-- Scalar expansion for a translated Gaussian log density after substitution. -/
theorem image_shift_log_eq (d u v : ℝ) :
    d*(u+d*v) - d^2*v/2 = d*u+d^2*v/2 := by ring

end NonparametricBayes.LocalAsymptoticNormality

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.PositiveRisk

/-! # A measurable representative of the separating functional
GV (2017), Proposition D.1, pp. 533–534. Event indicators and their
negatives force the Riesz representative into the unit interval a.e.
-/
@[expose] public section
open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal RealInnerProductSpace
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem ae_risk_dual_mem_Icc {g : Lp ℝ 2 μ} (h : ∀ f, ⟪g,f⟫ ≤ positiveRisk f) :
    ∀ᵐ x ∂μ, g x ∈ Icc (0:ℝ) 1 := by
  have he (s : Set X) (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
      0 ≤ (∫ x in s, g x ∂μ) ∧ (∫ x in s, g x ∂μ) ≤ μ.real s := by
    let u := indicatorConstLp 2 hs hμ (1:ℝ)
    have hu : ⟪g,u⟫ = ∫ x in s, g x ∂μ := by
      rw [real_inner_comm]
      exact L2.inner_indicatorConstLp_one hs hμ g
    have h1 := h u
    have h2 := h (-u)
    rw [inner_neg_right,hu] at h2
    rw [hu] at h1
    obtain ⟨h3,h4⟩ := positiveRisk_eq_measureReal_and_positiveRisk_eq_zero hs hμ
    exact ⟨neg_nonpos.mp (h2.trans_eq h4), h1.trans_eq h3⟩
  have hl := ae_le_of_forall_setIntegral_le (integrable_const (0:ℝ)) (l2_integrable g)
    (fun s hs hμ => by simpa using (he s hs hμ.ne).1)
  have hu := ae_le_of_forall_setIntegral_le (l2_integrable g) (integrable_const (1:ℝ))
    (fun s hs hμ => by simpa using (he s hs hμ.ne).2)
  exact hl.and hu

/-- A test valid at every sample point, with no exceptional set in its
range constraint. The same test works for all members of S. -/
theorem exists_risk_witness {S : Set (Lp ℝ 2 μ)} {δ : ℝ}
    (hs : Convex ℝ S) (h : ∀ f ∈ S, δ ≤ positiveRisk f) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      ∀ f ∈ S, δ ≤ ∫ x, g x * f x ∂μ := by
  obtain ⟨L,hL,hs'⟩ := exists_uniform_separator hs continuous_positiveRisk convexOn_positiveRisk
    positiveRisk_nonneg positiveRisk_smul h
  let u := (toDual ℝ (Lp ℝ 2 μ)).symm L
  have he (f : Lp ℝ 2 μ) : ⟪u,f⟫ = L f := toDual_symm_apply
  have hu := ae_risk_dual_mem_Icc (g := u) (fun f => (he f).trans_le (hL f))
  let g := fun x => max 0 (min 1 (u x))
  have hm : Measurable g := measurable_const.max
    (measurable_const.min (Lp.stronglyMeasurable u).measurable)
  refine ⟨g,hm,fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_⟩
  intro f hf
  refine (hs' f hf).trans_eq ?_
  rw [← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  simp [g,min_eq_right hx.2,max_eq_right hx.1,mul_comm]

end NonparametricBayes

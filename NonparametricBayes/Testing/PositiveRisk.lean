/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import NonparametricBayes.Testing.UniformSeparator

/-! # Positive-part risk on a Hilbert space
GV (2017), Proposition D.1, pp. 533–534. Work on the space of
square-integrable majorants. Only the reference measure is finite.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def positiveRisk (f : Lp ℝ 2 μ) := ∫ x, max (f x) 0 ∂μ

theorem l2_integrable (f : Lp ℝ 2 μ) : Integrable (fun x => f x) μ :=
  (Lp.memLp f).integrable (by norm_num)

theorem continuous_positiveRisk : Continuous (positiveRisk (μ := μ)) := by
  let u : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1
  have he : positiveRisk (μ := μ) = fun f => ⟪u,Lp.posPart f⟫ := by
    funext f
    unfold u
    rw [L2.inner_indicatorConstLp_one,setIntegral_univ]
    exact integral_congr_ae (Lp.coeFn_posPart f).symm
  rw [he]
  exact continuous_const.inner Lp.continuous_posPart

omit [IsFiniteMeasure μ] in
theorem positiveRisk_nonneg (f : Lp ℝ 2 μ) : 0 ≤ positiveRisk f :=
  integral_nonneg fun _ => le_max_right _ _

omit [IsFiniteMeasure μ] in
theorem positiveRisk_smul (a : ℝ) (ha : 0 ≤ a) (f : Lp ℝ 2 μ) :
    positiveRisk (a • f) = a * positiveRisk f := by
  rw [positiveRisk,positiveRisk,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a f] with x hx
  simp only [hx,Pi.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ ha,mul_zero]

theorem convexOn_positiveRisk : ConvexOn ℝ univ (positiveRisk (μ := μ)) := by
  refine ⟨convex_univ,?_⟩
  intro f _ g _ a b ha hb _
  rw [smul_eq_mul a (positiveRisk f),smul_eq_mul b (positiveRisk g),
    ← positiveRisk_smul a ha,← positiveRisk_smul b hb]
  suffices ∀ u v : Lp ℝ 2 μ, positiveRisk (u+v) ≤ positiveRisk u + positiveRisk v from this _ _
  intro u v
  have hu := (l2_integrable u).pos_part
  have hv := (l2_integrable v).pos_part
  unfold positiveRisk
  rw [← integral_add hu hv]
  refine integral_mono_ae ((l2_integrable _).pos_part) (hu.add hv) ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx,Pi.add_apply]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

omit [IsFiniteMeasure μ] in
theorem positiveRisk_eq_measureReal_and_positiveRisk_eq_zero {s : Set X} (hs : MeasurableSet s)
    (hμ : μ s ≠ ∞) :
    positiveRisk (indicatorConstLp 2 hs hμ (1:ℝ)) = μ.real s ∧
    positiveRisk (-indicatorConstLp 2 hs hμ (1:ℝ)) = 0 := by
  let u := indicatorConstLp 2 hs hμ (1:ℝ)
  have hp : ∀ᵐ x ∂μ, 0 ≤ u x := by
    filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 μ _ s hs hμ (1:ℝ)] with x hx
    unfold u
    rw [hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  constructor
  · have he : positiveRisk u = ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp,@indicatorConstLp_coeFn _ _ _ 2 μ _ s hs hμ (1:ℝ)] with x hx he
      exact (max_eq_left hx).trans he
    rw [show positiveRisk (indicatorConstLp 2 hs hμ (1:ℝ)) = _ from he,integral_indicator hs,
      setIntegral_const,smul_eq_mul,mul_one]
  · suffices positiveRisk (-u) = ∫ _ : X, (0:ℝ) ∂μ by simpa using this
    apply integral_congr_ae
    filter_upwards [hp,Lp.coeFn_neg u] with x hx he
    simp only [he,Pi.neg_apply,max_eq_right (neg_nonpos.mpr hx)]

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ProjectedLikelihood
public import NonparametricBayes.Contraction.StrongTesting

/-! # Direct evidence bounds for Bayes factors
GV (2017), Theorem 10.24(ii), p. 300. A summable ratio of
restricted numerator masses to evidence thresholds suffices.
There is no bound on the Bayes factor itself on rejection sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem measurable_bayesFactor {X : Type*} [MeasurableSpace X] (P Q : Measure X) :
    Measurable (bayesFactor P Q) :=
  (Measure.measurable_rnDeriv _ _).div (Measure.measurable_rnDeriv _ _)

theorem withDensity_bayesFactor_le {X : Type*} [MeasurableSpace X] (A B : Measure X)
    [IsFiniteMeasure A] [IsFiniteMeasure B] :
    B.withDensity (bayesFactor A B) ≤ A := by
  let M := A+B
  have ha : A ≪ M := Measure.AbsolutelyContinuous.rfl.add_right _
  have hb : B ≪ M := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hh : ∀ᵐ x ∂M, B.rnDeriv M x * bayesFactor A B x ≤ A.rnDeriv M x := by
    filter_upwards [Measure.rnDeriv_ne_top B M] with x hx
    by_cases hz : B.rnDeriv M x = 0
    · rw [hz,zero_mul]
      exact bot_le
    exact (ENNReal.mul_div_cancel hz hx).le
  have ht := withDensity_mono (μ := M) (f := B.rnDeriv M * bayesFactor A B)
    (g := A.rnDeriv M) hh
  rwa [withDensity_mul M (Measure.measurable_rnDeriv _ _) (measurable_bayesFactor A B),
    Measure.withDensity_rnDeriv_eq _ _ hb,Measure.withDensity_rnDeriv_eq _ _ ha] at ht

theorem bayesFactor_weighted_le {X : Type*} [MeasurableSpace X] {A B P : Measure X}
    [IsFiniteMeasure A] [IsFiniteMeasure B] {Z : X → ℝ≥0∞}
    (hm : Measurable Z) (hb : P.withDensity Z ≤ B)
    {s : Set X} (hs : MeasurableSet s) :
    (∫⁻ x in s, Z x * bayesFactor A B x ∂P) ≤ A s := by
  have h := measurable_bayesFactor A B
  rw [← withDensity_apply _ hs]
  change P.withDensity (Z * bayesFactor A B) s ≤ A s
  rw [withDensity_mul _ hm h]
  refine le_trans ?_ (withDensity_bayesFactor_le A B s)
  rw [withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl hb) le_rfl

theorem ae_tendsto_bayesFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {A B P : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (A n)] [∀ n, IsFiniteMeasure (B n)]
    {Y : ∀ n, Ω → X n} (hy : ∀ n, MeasurePreserving (Y n) μ (P n))
    {Z : ∀ n, X n → ℝ≥0∞} (hm : ∀ n, Measurable (Z n))
    (hb : ∀ n, (P n).withDensity (Z n) ≤ B n)
    {z : ℕ → ℝ≥0∞} (hz : ∀ n, z n ∈ Ioo 0 ∞)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, z n ≤ Z n (Y n ω))
    (s : ∀ n, Set (X n)) (hs : ∀ n, MeasurableSet (s n))
    (ht : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Y n ω ∈ s n)
    (hu : (∑' n, (z n)⁻¹ * A n (s n)) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => bayesFactor (A n) (B n) (Y n ω)) atTop (𝓝 0) := by
  let f := fun n => (s n).indicator
    (fun x => (z n)⁻¹ * (Z n x * bayesFactor (A n) (B n) x))
  have hf (n) : Measurable (f n) :=
    (measurable_const.mul ((hm n).mul (measurable_bayesFactor _ _))).indicator (hs n)
  have hi : (∑' n, ∫⁻ ω, f n (Y n ω) ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top hu (tsum_le_tsum fun n => ?_)
    rw [(hy n).lintegral_comp (hf n)]
    unfold f
    rw [lintegral_indicator (hs n),lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hz n).1.ne')]
    exact mul_le_mul' le_rfl (bayesFactor_weighted_le (hm n) (hb n) (hs n))
  have hh := ae_tendsto_rejects_of_summable (f := fun n ω => f n (Y n ω))
    (fun n => ((hf n).comp (hy n).measurable).aemeasurable) hi
  filter_upwards [hh,he,ht] with ω hw he' ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [he',ht'] with n hn hs'
  dsimp only [f]
  rw [indicator_of_mem hs']
  exact le_trans (by rw [← mul_assoc,ENNReal.inv_mul_cancel (hz n).1.ne' (hz n).2.ne,one_mul])
    (mul_le_mul' le_rfl (mul_le_mul' hn le_rfl))

end NonparametricBayes

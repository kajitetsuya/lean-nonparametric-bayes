/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.JointTransport

/-! # Joint approximation by a finite coordinate table
GV (2017), Theorem 12.2, pp. 364–365, Every test is projected to the same finite table. The cost of the projection is measured before choosing the test.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials
variable {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {E : Ω × (Fin n → ℝ) → ℝ}
    {a : Ω → Fin n → Fin m → ℝ} {b : GoalMean I}
    {Y : Ω × (Fin n → ℝ) → I → ℝ}

def tabCost (ι : I → Fin m) (a : Ω → Fin n → Fin m → ℝ)
    (E : Ω × (Fin n → ℝ) → ℝ) (b : GoalMean I) (ω : Ω) :=
  fee ι (a ω) b + ∫⁻ u, ENNReal.ofReal (E (ω,u)) ∂exponentials n

theorem tabCost_measurable (ι : I → Fin m) (ha : Measurable a) (he : Measurable E)
    (b : GoalMean I) : Measurable (tabCost ι a E b) :=
  ((fee_measurable _ _ _).comp ha).add he.ennreal_ofReal.lintegral_prod_right'

theorem mean_le_integral {g : Ω → ℝ} (hg : Integrable g P) :
    ENNReal.ofReal (∫ x, g x ∂P) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂P := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

theorem jointBound_exponentials (ι : I → Fin m) (ha : Measurable a) (he : Measurable E)
    (hb : ∀ z, |E z| ≤ 2)
    (hd : ∀ᵐ z ∂P.prod (exponentials n), ∀ φ, LipschitzTest φ →
      |φ (Y z) - φ (projected ι (a z.1) z.2)| ≤ E z) (b : GoalMean I) :
    JointBound P (exponentials n) Y b (tabCost ι a E b) := by
  refine ⟨fun φ z => φ (projected ι (a z.1) z.2),E,he,fun φ hφ => ⟨
    projected_measurable (ha.comp measurable_fst) measurable_snd ι hφ,fun _ => hφ.1 _⟩,hd,?_⟩
  filter_upwards with x
  have hi : Integrable (fun y => E (x,y)) (exponentials n) :=
    Integrable.of_bound (he.comp measurable_prodMk_left).aestronglyMeasurable 2
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _))
  refine ⟨hi,fun φ hφ => ENNReal.ofReal_add_le.trans
    (add_le_add (fee_le _ _ b hφ) ?_)⟩
  exact mean_le_integral hi

theorem tab_le (ι : I → Fin m) {a : Fin n → Fin m → ℝ} {U : (Fin n → ℝ) → I → ℝ}
    {e : (Fin n → ℝ) → ℝ} (hi : Integrable e (exponentials n))
    (hd : ∀ᵐ y ∂exponentials n, ∀ φ, LipschitzTest φ →
      |φ (U y) - φ (projected ι a y)| ≤ e y)
    {r : ℝ} (hc : ∀ φ, LipschitzTest φ →
      AEMeasurable (fun y => φ (U y)) (exponentials n) ∧
      |(∫ y, φ (U y) ∂exponentials n)-b φ| ≤ r) :
    fee ι a b ≤ ENNReal.ofReal r + ∫⁻ y, ENNReal.ofReal (e y) ∂exponentials n := by
  refine iSup_le fun φ => ?_
  obtain ⟨hm,hh⟩ := hc _ φ.2
  have hu : Integrable (fun y => φ.val (U y)) (exponentials n) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ =>
      (Real.norm_eq_abs _).trans_le (φ.2.1 _))
  have hl := projected_integrable ι a φ.2
  have he := (abs_integral_le_integral_abs (μ := exponentials n)
    (f := fun y => φ.val (U y)-φ.val (projected ι a y))).trans
    (integral_mono_ae (hu.sub hl).abs hi (hd.mono fun _ h => h _ φ.2))
  rw [integral_sub hu hl,abs_sub_comm] at he
  refine (ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans
    ((add_le_add he hh).trans_eq (add_comm _ _)))).trans ?_
  exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl (mean_le_integral hi))

end NonparametricBayes.OuterTest

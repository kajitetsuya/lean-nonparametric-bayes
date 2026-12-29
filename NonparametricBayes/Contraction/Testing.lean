/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Update

/-!
# Testing bounds for arbitrary weighted updates

GV (2017), (8.7), pp. 197–198. The experiment need not consist of independent
observations. Allow any common dominating risk bound outside an exceptional set.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace NonparametricBayes

/-- Pointwise testing inequality. The two charges may overlap and need not sum to
exactly one. This permits composite tests and measurable majorants. -/
theorem split_risk_le {q a b u : ℝ≥0∞} (hq : q ≤ 1) (hab : 1 ≤ a + b) (hu : q ≤ u) :
    q ≤ a + b * u := by
  calc
    q = 1 * q := (one_mul _).symm
    _ ≤ (a + b) * q := by gcongr
    _ = a * q + b * q := add_mul _ _ _
    _ ≤ a * 1 + b * u := by gcongr
    _ = _ := by rw [mul_one]

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} {π : Measure Θ} {w : X → Θ → ℝ≥0∞}
    {s : Set Θ} {E : Set X} {a b : X → ℝ≥0∞} {z : ℝ≥0∞}

/-- A nonasymptotic integrated bound on the update's mass of a bad set.
The exceptional set can include zero or infinite normalizers. The prior may be
improper. Both the charges and the weight may depend on the entire sample.
Compare GV (8.7) and the expectation calculation on p. 198. -/
theorem expected_update_le [SFinite P] [SFinite π] (F : X → Measure Θ)
    [∀ x, IsProbabilityMeasure (F x)]
    (hw : Measurable (Function.uncurry w)) (hs : MeasurableSet s)
    (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, 1 ≤ a x + b x)
    (hE : MeasurableSet E) (hz : z ≠ 0)
    (hgood : ∀ x ∉ E, z ≤ ∫⁻ θ, w x θ ∂π)
    (hfin : ∀ x ∉ E, (∫⁻ θ, w x θ ∂π) < ∞) :
    (∫⁻ x, weightedUpdate π (w x) (F x) s ∂P) ≤
      (∫⁻ x, a x ∂P) + P E + z⁻¹ * ∫⁻ θ in s, ∫⁻ x, b x * w x θ ∂P ∂π := by
  have hbw : Measurable (Function.uncurry (fun x θ => b x * w x θ)) :=
    (hb.comp measurable_fst).mul hw
  have hi : Measurable (E.indicator (1 : X → ℝ≥0∞)) :=
    measurable_const.indicator hE
  calc
    _ ≤ ∫⁻ x, (a x + E.indicator 1 x) + z⁻¹ * (∫⁻ θ in s, b x * w x θ ∂π) ∂P := by
      refine lintegral_mono fun x => ?_
      have hq : weightedUpdate π (w x) (F x) s ≤ 1 := prob_le_one
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact hq.trans ((le_add_self).trans le_self_add)
      rw [indicator_of_notMem hx, add_zero]
      have he : (∫⁻ θ, w x θ ∂π) ∈ Ioo 0 ∞ :=
        ⟨lt_of_lt_of_le (pos_iff_ne_zero.mpr hz) (hgood x hx), hfin x hx⟩
      have hm : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm, mul_left_comm]
      apply split_risk_le hq (hab x)
      rw [weightedUpdate_apply he hs, ← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_le_div_left (hgood x hx) _
    _ = _ := by
      have hm : Measurable (fun x => ∫⁻ θ in s, b x * w x θ ∂π) :=
        hbw.lintegral_prod_right
      have hai : Measurable (fun x => a x + E.indicator 1 x) := ha.add hi
      rw [lintegral_add_left hai, lintegral_add_left ha, lintegral_indicator_one hE,
        lintegral_const_mul _ hm, lintegral_lintegral_swap hbw.aemeasurable]

/-- The absolutely continuous portion of an alternative suffices for the
change-of-law bound in GV (8.7). No domination of the alternative is assumed. -/
theorem weighted_miss_le (P Q : Measure X) (hb : Measurable b) :
    (∫⁻ x, b x * Q.rnDeriv P x ∂P) ≤ ∫⁻ x, b x ∂Q := by
  calc
    _ = ∫⁻ x, b x ∂P.withDensity (Q.rnDeriv P) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv Q P) hb]
      simp only [Pi.mul_apply, mul_comm]
    _ ≤ _ := lintegral_mono' (Measure.withDensity_rnDeriv_le Q P) le_rfl

/-- One integrated miss bound suffices for an entire alternative, even if
the alternatives have singular components. GV §8.2, pp. 197–198. -/
theorem expected_update_rnDeriv_le [SFinite P] [SFinite π] (F : X → Measure Θ)
    [∀ x, IsProbabilityMeasure (F x)] (Q : Θ → Measure X)
    (hw : Measurable (Function.uncurry (fun x θ => (Q θ).rnDeriv P x)))
    (hs : MeasurableSet s) (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ x, 1 ≤ a x + b x) (hE : MeasurableSet E) (hz : z ≠ 0)
    (hgood : ∀ x ∉ E, z ≤ ∫⁻ θ, (Q θ).rnDeriv P x ∂π)
    (hfin : ∀ x ∉ E, (∫⁻ θ, (Q θ).rnDeriv P x ∂π) < ∞) :
    (∫⁻ x, weightedUpdate π (fun θ => (Q θ).rnDeriv P x) (F x) s ∂P) ≤
      (∫⁻ x, a x ∂P) + P E + z⁻¹ * ∫⁻ θ in s, ∫⁻ x, b x ∂Q θ ∂π :=
  (expected_update_le F hw hs ha hb hab hE hz hgood hfin).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl
      (lintegral_mono fun θ => weighted_miss_le P (Q θ) hb)))

end NonparametricBayes

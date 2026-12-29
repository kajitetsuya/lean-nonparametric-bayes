/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BallGrowth

/-! # Convexly supported priors
GV (2017), Theorem 9.1, pp. 234–235. The small ball may
meet the boundary. Contraction toward its center takes the
larger intersection into the smaller one.
-/
@[expose] public section
open MeasureTheory Set Metric Module
open scoped ENNReal
namespace NonparametricBayes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ π : Measure E} [Measure.IsAddHaarMeasure μ] {S : Set E}

theorem convex_ball_growth_le (h : Convex ℝ S) {x : E} (hx : x ∈ S)
    {r t : ℝ} (ht : 1 ≤ t) :
    μ (S ∩ ball x (t*r)) ≤ ENNReal.ofReal (t^finrank ℝ E) * μ (S ∩ ball x r) := by
  have hp := zero_lt_one.trans_le ht
  have hs : S ∩ ball x (t*r) ⊆ AffineMap.homothety x t '' (S ∩ ball x r) := by
    rintro y ⟨hy,hd⟩
    have hi := inv_pos.mpr hp
    refine ⟨AffineMap.homothety x t⁻¹ y,⟨?_,?_⟩,?_⟩
    · have hl := h hx hy (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
        hi.le (sub_add_cancel 1 t⁻¹)
      change t⁻¹ • (y-x) + x ∈ S
      rw [show t⁻¹ • (y-x) + x = (1-t⁻¹) • x + t⁻¹ • y by rw [smul_sub,sub_smul,one_smul];abel]
      exact hl
    · rw [mem_ball,dist_homothety_center,Real.norm_eq_abs,abs_of_pos hi,
        ← div_eq_inv_mul,div_lt_iff₀ hp,mul_comm r,dist_comm x y]
      exact mem_ball.mp hd
    simp [AffineMap.homothety_def,vsub_eq_sub,vadd_eq_add,smul_inv_smul₀ hp.ne']
  exact (measure_mono hs).trans_eq (by
    rw [Measure.addHaar_image_homothety,abs_of_pos (pow_pos hp _)])

theorem ballGrowth_of_convex_bounds (h : Convex ℝ S) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hh : ∀ V, MeasurableSet V → ENNReal.ofReal a * μ (S ∩ V) ≤ π V ∧
      π V ≤ ENNReal.ofReal b * μ (S ∩ V)) :
    BallGrowth π S (b/a) (finrank ℝ E) := by
  intro x hx r _ t ht
  have ht' := zero_lt_one.trans_le ht
  refine (hh _ measurableSet_ball).2.trans ?_
  refine (mul_le_mul' le_rfl (convex_ball_growth_le h hx ht)).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (hh _ measurableSet_ball).1)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_mul' ha.le]
  exact le_of_eq (by rw [mul_right_comm (b/a),div_mul_cancel₀ _ ha.ne'])

theorem ballGrowth_of_density {f : E → ℝ≥0∞} (h : Convex ℝ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hf : ∀ᵐ x ∂μ.restrict S, f x ∈ Icc (ENNReal.ofReal a) (ENNReal.ofReal b)) :
    BallGrowth ((μ.restrict S).withDensity f) S (b/a) (finrank ℝ E) := by
  apply ballGrowth_of_convex_bounds (μ := μ) h ha hb
  intro V hV
  rw [withDensity_apply _ hV,inter_comm S V,← Measure.restrict_apply hV,
    ← setLIntegral_const,← setLIntegral_const]
  exact ⟨lintegral_mono_ae (ae_restrict_of_ae (hf.mono fun _ hx => hx.1)),
    lintegral_mono_ae (ae_restrict_of_ae (hf.mono fun _ hx => hx.2))⟩

end NonparametricBayes

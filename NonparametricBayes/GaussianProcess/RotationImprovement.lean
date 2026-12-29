/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianSections

/-! # A finite Anderson constant implies the sharp constant
GV (2017), Proposition 11.19, p. 319, and Lemma K.12.
A product rotation squares the shifted probability but
requires only one use of the assumed uniform constant.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {t : ℝ}

def ShiftComparison (μ : Measure E) (t : ℝ) :=
  ∀ S : Set E, IsClosed S → Convex ℝ S → NegStable S →
    ∀ w, μ (shiftPreimage S w) ≤ ENNReal.ofReal (exp t)*μ S

theorem measure_prod_reflectedPair_eq (hc : (∫ x, x ∂μ) = 0) {S : Set E}
    (hs : IsClosed S) (w : E) :
    (μ.prod μ) (reflectedPair S w) = μ (shiftPreimage S w)^2 := by
  have hm : MeasurePreserving (ContinuousLinearMap.rotation (Real.pi/4)) (μ.prod μ) (μ.prod μ) :=
    ⟨(ContinuousLinearMap.rotation (E := E) (Real.pi/4)).measurable,IsGaussian.map_rotation_eq_self hc _⟩
  rw [← hm.measure_preimage (reflectedPair_closed hs w).measurableSet.nullMeasurableSet,
    preimage_rotation_pi_eq_shiftPreimage,Measure.prod_prod,sq]

theorem ShiftComparison.improve (h : ShiftComparison μ t) (hc : (∫ x, x ∂μ) = 0) :
    ShiftComparison μ (t/2) := by
  intro S hs hv hn w
  have he : μ (shiftPreimage S w)^2 ≤ ENNReal.ofReal (exp t)* μ S^2 := by
    rw [← measure_prod_reflectedPair_eq hc hs]
    have hz : (μ.prod μ) (reflectedPair S 0) = μ S^2 := by
      rw [measure_prod_reflectedPair_eq hc hs,
          show shiftPreimage S 0 = S by ext; simp [shiftPreimage]]
    rw [← hz,Measure.prod_apply_symm (reflectedPair_closed hs w).measurableSet,
      Measure.prod_apply_symm (reflectedPair_closed hs 0).measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [preimage_reflectedPair_eq_shiftPreimage,preimage_reflectedPair_eq_shiftPreimage,smul_zero,
      show shiftPreimage (halfSection S v) 0 = halfSection S v by ext; simp [shiftPreimage]]
    exact h _ (halfSection_closed hs v) (halfSection_convex hv v) (negStable_halfSection hn v) _
  have hh : μ (shiftPreimage S w)^2 ≤ (ENNReal.ofReal (exp (t/2))*μ S)^2 := by
    rw [mul_pow,← ENNReal.ofReal_pow (exp_pos _).le,sq (exp _),← exp_add,add_halves]
    exact he
  by_contra! hlt
  rw [sq,sq] at hh
  exact hh.not_gt ((mul_le_mul' le_rfl hlt.le).trans_lt
    (ENNReal.mul_lt_mul_left (lt_of_le_of_lt bot_le hlt).ne' (measure_ne_top _ _) hlt))

theorem ShiftComparison.sharp (h : ShiftComparison μ t) (hc : (∫ x, x ∂μ) = 0) :
    ShiftComparison μ 0 := by
  have hh (n : ℕ) : ShiftComparison μ (t/2^n) := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ,← div_div]; exact ih.improve hc
  intro S hs hv hn w
  have ht : Tendsto (fun n : ℕ => t/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have he := ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp ht)
  exact ge_of_tendsto (ENNReal.Tendsto.mul he (Or.inr (measure_ne_top _ _))
    tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top))
    (.of_forall fun n => hh n S hs hv hn w)

end NonparametricBayes

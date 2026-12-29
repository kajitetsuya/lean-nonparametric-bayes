/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ScalarReserve

/-! # Gaussian coordinate recovery from an arbitrary local witness
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10. The exponent pays separately for
the noise bound, the predicted width of the witness, and its prior cost.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw

variable {M : Measure ℝ} [IsProbabilityMeasure M] {a b t y g r u z : ℝ}

def miss (t g r : ℝ) := {f : ℝ | r < |t*(f-g)|}

theorem measurableSet_miss (t g r : ℝ) : MeasurableSet (miss t g r) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem head_scores_le (hy : y ∈ good (t*g) a) (hr : 2*a ≤ r) :
    (∀ f, |t*(f-g)| ≤ b → y^2/2-(a+b)^2/2 ≤ score t y f) ∧
    ∀ f ∈ miss t g r, score t y f ≤ y^2/2-r^2/8 := by
  change |y-t*g| ≤ a at hy
  have hn : 0 ≤ a := (abs_nonneg _).trans hy
  constructor
  · intro f hf
    have ha : |y-t*f| ≤ a+b := by
      rw [mul_sub,abs_sub_comm] at hf
      exact (abs_sub_le y (t*g) (t*f)).trans (add_le_add hy hf)
    rw [score_eq]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) ha 2,sq_abs (y-t*f)]
  intro f hf
  change r < |t*(f-g)| at hf
  rw [mul_sub] at hf
  have ha : r/2 ≤ |y-t*f| := by
    rw [abs_sub_comm]
    linarith [abs_sub_le (t*f) y (t*g)]
  rw [score_eq]
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ r/2) ha 2,sq_abs (y-t*f)]

theorem head_recovery_le (hy : y ∈ good (t*g) a) (hr : 2*a ≤ r)
    (hu : (a+b)^2/2+z+u ≤ r^2/8) {W : Set ℝ} (hw : MeasurableSet W)
    (hm : ENNReal.ofReal (exp (-z)) ≤ M W) (hs : ∀ f ∈ W, |t*(f-g)| ≤ b) :
    reverseLaw M t y (miss t g r) ≤ ENNReal.ofReal (exp (-u)) := by
  obtain ⟨h₁,h₂⟩ := head_scores_le (b := b) hy hr
  have he := (mul_le_mul' le_rfl hm).trans (ofReal_le_lintegral_likelihood (M := M) hw (fun f hf =>
    h₁ f (hs f hf)))
  rw [reverseLaw,updateKernel_apply,
      weightedUpdate_apply (lintegral_likelihood_mem_Ioo_zero M t y) (measurableSet_miss _ _ _)]
  refine (ENNReal.div_le_iff (lintegral_likelihood_mem_Ioo_zero M t y).1.ne'
    (lintegral_likelihood_mem_Ioo_zero M t y).2.ne).mpr ?_
  refine le_trans ?_ (mul_le_mul' le_rfl he)
  refine le_trans (b := ∫⁻ _f in miss t g r, ENNReal.ofReal (exp (y^2/2-r^2/8)) ∂M)
    (setLIntegral_mono' (measurableSet_miss _ _ _) fun f hf =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (h₂ f hf))) ?_
  rw [setLIntegral_const]
  refine (mul_le_mul' le_rfl prob_le_one).trans ?_
  rw [mul_one,← ENNReal.ofReal_mul (exp_pos (y^2/2-(a+b)^2/2)).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem scaled_head_le {H : Measure ℝ} [IsProbabilityMeasure H] {s : ℝ}
    (hy : y ∈ good (t*g) a) (hr : 2*a ≤ r) (hu : (a+b)^2/2+z+u ≤ r^2/8)
    {W : Set ℝ}
    (hm : ENNReal.ofReal (exp (-z)) ≤ H W) (hs : ∀ f ∈ W, |t*(s*f-g)| ≤ b) :
    reverseLaw (scaleLaw H s) t y (miss t g r) ≤ ENNReal.ofReal (exp (-u)) := by
  have he : MeasurableSet {f | |t*(f-g)| ≤ b} := measurableSet_le (by fun_prop) measurable_const
  refine head_recovery_le hy hr hu he ?_ (fun _ hf => hf)
  rw [scaleLaw,Measure.map_apply (by fun_prop) he]
  exact hm.trans (measure_mono hs)

end NonparametricBayes.HeavyTailedSeries

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.PosteriorBlock
public import NonparametricBayes.Series.HorseshoeFloor

/-! # Nonconcentration on a single block coordinate
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2, PDF p. 8. A fixed interval of positive base mass
suffices. The base distribution can lack all positive moments.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw
    isProbabilityMeasure_scaleLaw

variable {H : Measure ℝ} [IsProbabilityMeasure H] {t g y s b : ℝ}

def separated (t g : ℝ) := {f : ℝ | 1 ≤ |t*(f-g)|}

theorem measurableSet_separated (t g) : MeasurableSet (separated t g) :=
  measurableSet_le measurable_const (by fun_prop)

def remote (b : ℝ) := Icc (3/b) (3/b+1)

omit [IsProbabilityMeasure H] in
theorem remote_positive {C p : ℝ} (hf : IntervalFloor H C p) (b : ℝ) : 0 < H (remote b) :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
    (hf (3/b) 1 (|3/b|+1) zero_lt_one le_rfl)

def floorMass (H : Measure ℝ) (b : ℝ) :=
  ENNReal.ofReal (exp (-((3/b+3)^2/2))) * H (remote b)

theorem mem_separated (hb : 0 < b) (hs : b ≤ t*s) (hg : |t*g| ≤ 1)
    {z : ℝ} (hz : z ∈ remote b) : s*z ∈ separated t g := by
  have he : 3 ≤ b*z := by rw [mul_comm];exact (div_le_iff₀ hb).mp hz.1
  have hu : 0 ≤ z := le_trans (by positivity) hz.1
  change 1 ≤ |t*(s*z-g)|
  rw [mul_sub,← mul_assoc]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hs hu,le_abs_self (t*g)] :
    1 ≤ t*s*z-t*g) (le_abs_self _)

theorem floorMass_le (hb : 0 < b) (hs : b ≤ t*s) (hu : t*s ≤ 1) (hg : |t*g| ≤ 1)
    (hy : y ∈ good (t*g) 1) :
    floorMass H b ≤ reverseLaw (scaleLaw H s) t y (separated t g) := by
  let M := scaleLaw H s
  let W := {f | f ∈ separated t g ∧ |t*f| ≤ 3/b+1}
  have hw : MeasurableSet W :=
    (measurableSet_separated t g).inter (measurableSet_le
      (show Measurable (fun f => |t*f|) by fun_prop) measurable_const)
  have hm : H (remote b) ≤ M W := by
    unfold M
    rw [scaleLaw,Measure.map_apply (by fun_prop) hw]
    refine measure_mono fun z hz => ⟨mem_separated hb hs hg hz,?_⟩
    have hx : 0 ≤ z := le_trans (by positivity) hz.1
    rw [← mul_assoc,abs_of_nonneg (mul_nonneg (hb.le.trans hs) hx)]
    exact (mul_le_of_le_one_left hx hu).trans hz.2
  have he : (∫⁻ f, likelihood t y f ∂M) ≤ ENNReal.ofReal (exp (y^2/2)) := by
    refine le_trans (b := ∫⁻ _f, ENNReal.ofReal (exp (y^2/2)) ∂M)
      (lintegral_mono fun f => ?_) (by simp)
    rw [likelihood,score_eq]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_self _ (by positivity)))
  rw [reverseLaw,updateKernel_apply,
      weightedUpdate_apply (lintegral_likelihood_mem_Ioo_zero _ _ _) (measurableSet_separated _ _)]
  have h0 := (lintegral_likelihood_mem_Ioo_zero M t y).1.ne'
  have hT := (lintegral_likelihood_mem_Ioo_zero M t y).2.ne
  apply (ENNReal.mul_le_mul_iff_left h0 hT).mp
  rw [ENNReal.div_mul_cancel h0 hT]
  refine (mul_le_mul' (mul_le_mul' le_rfl hm) he).trans ?_
  rw [mul_right_comm,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hw ?_) (lintegral_mono_set (show W ⊆ separated t g from
    fun _ h => h.1))
  intro f hf
  have hd : |y-t*f| ≤ 3/b+3 := by
    change |y-t*g| ≤ 1 at hy
    linarith [abs_sub_abs_le_abs_sub y (t*g),abs_sub y (t*f),hf.2]
  rw [likelihood,score_eq]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (by nlinarith [pow_le_pow_left₀ (abs_nonneg _) hd 2,sq_abs (y-t*f)]))

end NonparametricBayes.HeavyTailedSeries

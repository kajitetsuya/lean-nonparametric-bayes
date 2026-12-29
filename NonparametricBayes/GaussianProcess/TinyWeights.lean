/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ContaminationLimit
public import Mathlib.Probability.UniformOn

/-! # A strictly positive sequence with vacuous curvature bound
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorem 2 and (24), p. 11. The literal hypothesis allows the
specified lower-bound parameter to equal one. The example meets
the quadratic cap and the local variation condition globally.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

open scoped Topology

/-- The constant `1 / (n + 1) ^ 2`. -/
def variation (n : ℕ) := 1/(n+1:ℝ)^2
def weakWeight (n : ℕ) (y : ℝ) := variation n/(2*(1+y^2))
/-- The innovation window `3 * √(log n)`. -/
def window (n : ℕ) := 3*√(log n)
/-- The radius `n ^ (-1/4)`. -/
def witnessRadius (n : ℕ) := 1/√(√(n:ℝ))

theorem variation_pos (n : ℕ) : 0 < variation n := by unfold variation;positivity

theorem variation_le (n : ℕ) : variation n ≤ 1 := by
  rw [variation,div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem variation_le_one (n : ℕ) : n*variation n ≤ 1 := by
  rw [variation,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem weak_bounds (n : ℕ) (y : ℝ) :
    weakWeight n y ∈ Ioc (0:ℝ) (variation n/2) ∧
      weakWeight n y*y^2 ≤ variation n/2 := by
  have hv := variation_pos n
  rw [weakWeight]
  refine ⟨⟨by positivity,div_le_div_of_nonneg_left hv.le (by norm_num)
    (by nlinarith [sq_nonneg y])⟩,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem one_le_weakWeight (n : ℕ) (y : ℝ) :
    (1:ℝ)*(1-1) ≤ weakWeight n y*(1-weakWeight n y) := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := weak_bounds n y
  rw [sub_self,mul_zero]
  exact mul_nonneg h₁.le (by linarith [variation_le n])

theorem abs_weakWeight_le_variation (n : ℕ) (s t : ℝ) :
    |weakWeight n (s+t)-weakWeight n s| ≤ variation n := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := weak_bounds n (s+t)
  obtain ⟨⟨h₃,h₄⟩,_⟩ := weak_bounds n s
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem eventually_lt_window :
    ∀ᶠ n : ℕ in atTop, 2*√(log n) < window n ∧ 1 ≤ window n^2 := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  change 1 ≤ √(log n) at hn
  unfold window
  constructor <;> nlinarith

theorem tendsto_sq_witnessRadius :
    Tendsto (fun n : ℕ => n*(witnessRadius n)^2) atTop atTop := by
  refine (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change √(n:ℝ) = _
  rw [witnessRadius,div_pow,one_pow,sq_sqrt (by positivity)]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem weak_vanishing :
    Tendsto variation atTop (𝓝 0) ∧ Tendsto witnessRadius atTop (𝓝 0) ∧
    Tendsto (fun n => (witnessRadius n)^2+(variation n*window n)^2) atTop (𝓝 0) := by
  have he := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu : Tendsto variation atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) he))
  have hv : Tendsto witnessRadius atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp he))
  have hw : Tendsto (fun n => variation n * window n) atTop (𝓝 0) := by
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h₀ := hh.const_mul 3
    rw [mul_zero] at h₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
      (.of_forall fun n => mul_nonneg (variation_pos n).le (by unfold window;positivity)) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by positivity
    have hl : √(log n) ≤ n+1 := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [log_le_sub_one_of_pos hp]⟩
    change variation n*window n ≤ 3*(1/(n+1:ℝ))
    unfold variation window
    field_simp
    linarith
  exact ⟨hu,hv,by simpa using (hv.pow 2).add (hw.pow 2)⟩

end NonparametricBayes.RobustRegression

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.MixtureRisk

/-! # Vanishing of the prior contribution at the square-root scale
A comparison step for GV (2017), Theorem 12.2, pp. 364–365.
Growing prior mass and growing envelopes are permitted as long as
their product is little-o of the square root of the sample size.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace NonparametricBayes

theorem tendsto_beta_perturbation {a B : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hB : ∀ n, 0 ≤ B n)
    (h : Tendsto (fun n => B n * a n / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Real.sqrt n * (2 * B n)) * (a n / (a n + n))) atTop (𝓝 0) := by
  have hh := h.const_mul (2 : ℝ)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun n => by have ha' := ha n; have hb' := hB n; positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := hB n
  calc
    _ ≤ Real.sqrt n * (2 * B n) * (a n / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (ha n) hn' (le_add_of_nonneg_left (ha n))) (by positivity)
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hn'.le]
      ring

theorem tendsto_beta_perturbation_const {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => (Real.sqrt n * (2 * B)) * (a / (a + n))) atTop (𝓝 0) :=
  tendsto_beta_perturbation (a := fun _ => a) (B := fun _ => B) (fun _ => ha) (fun _ => hB)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-- Pointwise domination transfers convergence in outer probability.
The functions of the data need not be measurable. -/
theorem tendsto_outer_of_add_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω ≤ r n + Y n ω)
    (hY : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < Y n ω}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < X n ω}) atTop (𝓝 0) := by
  intro ε hε
  have he := half_pos hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY _ he)
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h, hr.eventually (gt_mem_nhds he)] with n hn hh
  apply measure_mono
  intro ω hw
  change ε < X n ω at hw
  change ε / 2 < Y n ω
  linarith [hn ω]

end NonparametricBayes

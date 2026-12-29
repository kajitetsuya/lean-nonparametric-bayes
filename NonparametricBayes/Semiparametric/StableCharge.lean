/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ChargeLimit

/-! # Vanishing relative defect
GV (2017), Theorem 12.17(iv), pp. 386–387. We may take any fixed number of separated scales before sending the precision to infinity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

theorem tendsto_relative {A B : ℕ → ℝ} {C : ℝ}
    (hA : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ A n)
    (hB : ∀ᶠ n in atTop, 0 ≤ B n)
    (h : ∀ L : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, L*B n ≤ L*e n + C*A n) :
    Tendsto (fun n => B n/A n) atTop (𝓝 0) := by
  obtain ⟨a,ha,hp⟩ := hA
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (max 0 (2*C/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  have h₃ := (div_lt_iff₀ hε).mp h₂
  obtain ⟨e,he,hl⟩ := h L
  filter_upwards [hp,hB,hl,he.eventually (gt_mem_nhds
    (show 0 < ε*a/2 by positivity))] with n hn hb hn' he'
  have hx := ha.trans_le hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hb hx.le),div_lt_iff₀ hx]
  apply lt_of_mul_lt_mul_left _ h₁.le
  have hh : e n < ε*A n/2 := he'.trans_le (by gcongr)
  linarith only [hn',mul_lt_mul_of_pos_right h₃ hx,mul_lt_mul_of_pos_left hh h₁]

variable {r C : ℝ} {c : ℕ → ℝ}

theorem tendsto_effective_sub_sampleVar (hr : 0 < r) (hC : 0 < C) (hc : compressed c C)
    (hu : compatible c (powerPrior r)) (h : c ≠ 0) :
    Tendsto (fun n =>
      (effective c (powerPrior r) n-(sampleVar c (powerPrior r) (noise n):ℝ))/
        effective c (powerPrior r) n) atTop (𝓝 0) := by
  refine tendsto_relative (C := overhead r C) (exists_eventually_le_effective h hu) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [effective,← spread_eq_postVar hu (noise_ne hn)]
    exact NNReal.coe_nonneg _
  intro L
  obtain ⟨J,hJ⟩ := exists_effective_sub_sampleVar_le hr hC hc hu L
  exact ⟨_,tendsto_prefix r c J,(eventually_gt_atTop 0).mono fun n hn => hJ n hn⟩

theorem tendsto_calibration_at_zero (hr : 0 < r) (hC : 0 < C) (hc : compressed c C)
    (hu : compatible c (powerPrior r)) (h : c ≠ 0) :
    Tendsto (fun n => gap c (powerPrior r) (noise n) 0) atTop (𝓝 0) := by
  let v := powerPrior r
  have hp := (eventually_gt_atTop 0).mono fun _ hn => functional_positive (power_pos r) hu h hn
  have hb (σ : ℝ) : bias c (powerPrior r) σ 0 = 0 := by
    rw [bias_eq]
    apply sumsTo.ordered_eq
    unfold sumsTo prefixSum
    simp [drift]
  unfold gap
  refine (tendsto_tvDist_gaussianReal_iff hp).mpr ⟨?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_effective_sub_sampleVar hr hC hc hu h) (.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0,hp] with n hn hh
    have hx : 0 < (postVar c v (noise n):ℝ) := hh.2
    have hy : 0 < (sampleVar c v (noise n):ℝ) := hh.1
    have hd : 0 ≤ (postVar c v (noise n):ℝ)-sampleVar c v (noise n) := by
      rw [← spread_eq_postVar hu (noise_ne hn)]
      exact NNReal.coe_nonneg _
    rw [abs_div,abs_sub_comm,abs_of_nonneg hd,abs_of_pos (add_pos hy hx)]
    exact div_le_div_of_nonneg_left hd hx (le_add_of_nonneg_left hy.le)
  simp only [hb,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
  exact tendsto_const_nhds

end NonparametricBayes.WhiteNoise

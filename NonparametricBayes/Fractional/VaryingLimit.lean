/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.VariablePrice
public import NonparametricBayes.Fractional.FixedTailLimit

/-! # Varying-power fractional posteriors
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 3, PDF pp. 7–8. The prefix price and the eventual
ratio lower bound suffice. Every radius log exponent strictly
above half the prefix log exponent works.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isMarkovKernel_posterior isMarkovKernel_directData

variable {ρ b L η τ A : ℝ} {p σ g : ℕ → ℝ}

theorem tendsto_benefit_mul_sq_sobolevRate (hb : 0 < b) (hr : 0 < ρ) (hu : ρ < 1) (he : 1 ≤ η)
    (ht : η/2 < τ) (C : ℝ) :
    Tendsto (fun n : ℕ => benefit ρ*(n*(sobolevRate b n*(log n)^τ)^2) -
      2*(C*(effective b 0 n * (log n)^η))) atTop atTop := by
  have hp := benefit_pos hr hu
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := ((tendsto_rpow_atTop (by linarith : 0 < 2*τ-η)).comp hl).const_mul_atTop hp
  refine tendsto_atTop_mono' atTop ?_ (tendsto_effective hb (le_refl 0))
  filter_upwards [hl.eventually (eventually_ge_atTop 1),hz.eventually (eventually_ge_atTop (2*C+1)),
    eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hn
  have hL : 1 ≤ log n := h₁
  have hL' := zero_lt_one.trans_le hL
  have hx : 0 < effective b 0 n := by unfold effective;positivity
  have he' : n*(sobolevRate b n)^2 = effective b 0 n := by
    have e : sobolevRate b n = effective b 0 n^(-b) := by
      simpa [baseRate,sobolevRate] using base_eq (by positivity : 0 < (n:ℝ)) b 0
    rw [e,← rpow_mul_natCast hx.le,show -b*((2:ℕ):ℝ) = -(2*b) by push_cast;ring,
      effective_rpow_eq_effective hb hn]
  have hh : 2*C+1 ≤ benefit ρ*(log n)^(2*τ-η) := h₂
  have h := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ effective b 0 n*(log n)^η)
  rw [mul_mul_mul_comm,← rpow_add hL',sub_add_cancel,
    show 2*τ = τ*((2:ℕ):ℝ) by push_cast;ring,rpow_mul_natCast hL'.le] at h
  rw [mul_pow,← mul_assoc (n:ℝ),he']
  linarith [le_mul_of_one_le_right hx.le (one_le_rpow hL (by linarith : 0 ≤ η))]

theorem contraction_varying_power (hb : 0 < b) (hl : 1 ≤ L) (hg : Hyper g b L)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i ≤ 1) (hs : ∀ i, 0 < σ i)
    (hr : 0 < ρ) (hu : ρ < 1)
    (he : 1 ≤ η) (ht : η/2 < τ) (ha : 0 ≤ A)
    (hi : ∀ᶠ n in atTop, ∀ i ≥ sobolevCut b n, IndexCondition b σ p i)
    (hz : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range (sobolevCut b n), z b σ p i) ≤
      A*(sobolevCut b n:ℝ)*(log n)^η) :
    let _ := isProbabilityMeasure_varying σ hp
    Tendsto (fun n => ∫⁻ y, posterior (varying σ p) ρ n y
      {f | sequenceDistance g f ≤ ENNReal.ofReal (sobolevRate b n*(log n)^τ)} ∂directData n g)
      atTop (𝓝 1) := by
  intro hm
  have hcond : ∀ᶠ i in atTop, IndexCondition b σ p i := by
    obtain ⟨n,hn⟩ := hi.exists
    exact (eventually_ge_atTop (sobolevCut b n)).mono hn
  obtain ⟨B,hB,hw⟩ := exists_baseline_le_add_z hb hs hp hcond
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_inside_of_outside
  refine tendsto_norm hr hu ?_ ?_
      (tendsto_benefit_mul_sq_sobolevRate hb hr hu he ht (prefixBudget b L B A ρ))
  · filter_upwards [hi,hz,hh.eventually (eventually_ge_atTop 1),
      eventually_gt_atTop (0:ℕ)] with n hei hez hhn hn
    exact pays_varying hb hl hr hu hp hq hs hg hB hw hn hhn he ha hei hez
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  have h : 0 < log n := hn
  unfold sobolevRate
  positivity

end NonparametricBayes.TemperedPosterior

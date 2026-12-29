/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TinyRadius
public import NonparametricBayes.GaussianProcess.FlatGridLoss

/-! # An all-sample-size obstruction for the printed logarithmic power
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 2, p. 11. No explicit shrinking condition appears in
Step 0. The structure posterior can select correctly while the
function posterior remains a point mass. Only a nonzero separation
from this point and predictive domination are needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

open Metric
open scoped Topology

theorem concentrates_dirac_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E} {r t : ℝ} (hf : ‖f‖ ≤ r) (ht : 0 ≤ t) :
    Concentrates (Measure.dirac 0) f r t := by
  intro A ha
  have hr := (norm_nonneg _).trans hf
  refine ⟨0,⟨0,subset_closure (zero_mem_shiftBody le_rfl),by simpa using hf⟩,?_⟩
  rw [Measure.dirac_apply_of_mem (mem_closedBall_self hr)]
  rw [zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,exp_zero,ENNReal.ofReal_one,mul_one]
  exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by linarith))

theorem zero_conditioning {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ} (hr : 0 ≤ r) {H : Set E} (hh : 0 ∈ H) :
    ProbabilityTheory.cond (Measure.dirac 0) (layerSet H r) = Measure.dirac 0 := by
  have he : (0:E) ∈ layerSet H r :=
    ⟨mem_closedBall_self zero_le_one,mem_iUnion₂.mpr ⟨0,hh,mem_closedBall_self (by positivity)⟩⟩
  rw [ProbabilityTheory.cond,Measure.dirac_apply_of_mem he,inv_one,one_smul]
  ext S hS
  rw [Measure.restrict_apply hS]
  by_cases hs : (0:E) ∈ S
  · rw [Measure.dirac_apply_of_mem (show (0:E) ∈ S ∩ layerSet H r from ⟨hs,he⟩),
      Measure.dirac_apply_of_mem hs]
  have hz : Measure.dirac (0:E) S = 0 := by simp [Measure.dirac_apply' _ hS,hs]
  exact (measure_mono_null inter_subset_left hz).trans hz.symm

theorem tiny_log_neg : 1+log tiny < 0 := by
  have ht : tiny < exp (-1) := by
    rw [exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) (exp_one_lt_three.trans (by norm_num))
  linarith [(log_lt_iff_lt_exp tiny_positive).mpr ht]

theorem tendsto_mul_log_rpow_zero (B : ℝ) :
    Tendsto (fun n : ℕ => B*(log n)^(1+log tiny)*(1/8)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (neg_pos.mpr tiny_log_neg)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  simpa [Function.comp_def] using (h.const_mul B).mul_const (1/8:ℝ)

theorem eventually_lintegral_posterior_log_rate_eq_one {Θ : Type*} [MeasurableSpace Θ]
    {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)]
    {prior : ℕ → Measure Θ} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel Θ (X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (X n) Θ} [∀ n, IsMarkovKernel (R n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    (hR : ∀ᶠ n in atTop, IsPosterior (prior n) (K n) (R n))
    (hd : ∀ᶠ n in atTop, P n ≪ K n ∘ₘ prior n) {D : Θ → ℝ} (hD : Measurable D)
    {d : ℝ} (hp : 0 < d) (he : ∀ᶠ n in atTop, ∀ᵐ θ ∂prior n, d ≤ D θ) (B : ℝ) :
    ∀ᶠ n in atTop,
      (∫⁻ x, R n x {θ | B*(log n)^(1+log tiny)*(1/8) ≤ D θ} ∂P n) = 1 := by
  filter_upwards [hR,hd,he,(tendsto_mul_log_rpow_zero B).eventually (ge_mem_nhds hp)] with n hr hb h
      ht
  exact full_event_eq_one hr hb (measurableSet_le measurable_const hD)
    (h.mono fun _ hh => ht.trans hh)

end NonparametricBayes.DeepGaussianProcess

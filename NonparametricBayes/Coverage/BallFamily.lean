/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SpectralPrior

/-! # A joint version for adaptive Gaussian balls
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.4), (2.7), and (3.1)–(3.2), pp. 5–7. The joint family is defined before substituting a measurable selector.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

theorem prior_measurable (i : ℕ) : Measurable (fun a => prior a i) := by
  have he : (fun a => prior a i) = fun a => ((HeavyTailedSeries.freq i)^(-(1+2*a:ℝ))).toNNReal := by
    funext a
    apply NNReal.eq
    have hx := zero_lt_one.trans_le (HeavyTailedSeries.freq_ge i)
    rw [prior_coe,Real.coe_toNNReal _ (by positivity)]
  rw [he]
  fun_prop

theorem variance_measurable (k : Seq) (n : ℝ) : Measurable (variance k n) := by
  refine Measurable.of_eval fun i => ?_
  have h := prior_measurable i
  unfold variance shrinkVariance
  fun_prop

theorem multiplier_measurable (k : Seq) (n : ℝ) (i : ℕ) :
    Measurable (fun a => multiplier k n a i) := by
  have h := prior_measurable i
  unfold multiplier shrinkage
  fun_prop

theorem estimate_measurable (k : Seq) (n : ℝ) {f : Seq → ℝ} (hf : Measurable f) :
    Measurable (fun y => estimate k n (f y) y) := by
  refine Measurable.of_eval fun i => ?_
  exact ((multiplier_measurable k n i).comp hf).mul ((measurable_pi_apply i).div_const _)

def family (k : Seq) (n : ℝ) {f : Seq → ℝ} (hf : Measurable f) : Kernel Seq Seq :=
  independentKernel (X := fun _ : ℕ => ℝ) fun i =>
    normalKernel ((measurable_pi_apply i).comp (estimate_measurable k n hf))
      ((measurable_pi_apply i).comp ((variance_measurable k n).comp hf))

theorem isMarkovKernel_family (k : Seq) (n : ℝ) {f : Seq → ℝ} (hf : Measurable f) :
    IsMarkovKernel (family k n hf) := by unfold family;infer_instance
attribute [instance] isMarkovKernel_family

theorem family_eq_sequenceLaw (k : Seq) (n : ℝ) {f : Seq → ℝ} (hf : Measurable f) (y : Seq) :
    family k n hf y = sequenceLaw (estimate k n (f y) y) (variance k n (f y)) := rfl

theorem family_apply (k : Seq) (n : ℝ) {f : Seq → ℝ} (hf : Measurable f) (y : Seq) :
    family k n hf y = posterior k 0 (prior (f y)) (noise n) y := by
  rw [family_eq_sequenceLaw]
  have he : estimate k n (f y) y = fun i =>
      shrinkMean 0 (prior (f y) i) (transformed k (noise n) i) (y i/k i) := by
    funext i;simp [estimate,multiplier,shrinkMean]
  rw [he]
  rfl

theorem isPosterior_sequenceLaw {k : Seq} (hk : ∀ i, k i ≠ 0) {n : ℝ} (hn : 0 < n) (a : ℝ) :
    IsPosterior (sequenceLaw (fun _ => 0) (prior a)) (experiment k (noise n))
      (family k n (measurable_const (a := a))) := by
  have he : family k n (measurable_const (a := a)) = posterior k 0 (prior a) (noise n) :=
    Kernel.ext fun y => family_apply k n (measurable_const (a := a)) y
  unfold IsPosterior
  rw [he]
  exact diagonal_posterior hk 0 (prior a) (v := noise n) (fun i => (noise_pos hn i).ne')

end NonparametricBayes.AdaptiveCredibleBall

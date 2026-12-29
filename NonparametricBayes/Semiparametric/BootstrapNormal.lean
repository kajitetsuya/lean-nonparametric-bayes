/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BoundedMeans
public import NonparametricBayes.DirichletLimit.BootstrapLaplace
public import NonparametricBayes.Semiparametric.LocalizedWeak
public import NonparametricBayes.Posterior.PartitionLaw

/-! # The Bayesian bootstrap of a mean along a filter of samples
The scaled error of the integral of a function under the Bayesian bootstrap is asymptotically normal if the sample variances converge and the maximum over the sample is of smaller order than the root of the sample size. The result is used here in the proof of Theorem 1 of Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), pp. 1032–1033.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.OneStep

open LaplaceTransform BridgeLimit FractionalPosterior
variable {X : Type*} [MeasurableSpace X] {f : X → ℝ}

/-- The Bayesian bootstrap of a mean is asymptotically normal along any filter of samples. -/
theorem tendsto_bootstrap_normal {I : Type*} {l : Filter I} {N : I → ℕ} (hN : Tendsto N l atTop)
    {x : ∀ i, Fin (N i) → X}
    {Q : I → Measure (ProbabilityMeasure X)} [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ᶠ i in l, IsDirichletProcess (∑ j, Measure.dirac (x i j)) (Q i))
    (hf : Measurable f) (hmax : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ j, |f (x i j)| ≤ ε*√(N i)) {v : ℝ≥0}
    (hv : Tendsto (fun i => varianceRow (x i) f) l (𝓝 v)) :
    Tendsto (fun i => law (Q i) (((measurable_atMeasure hf).sub_const (empirical f (x i))).const_mul √(N i))) l (𝓝 (centered v)) := by
  have hz : Tendsto (fun i => 1/((N i:ℝ)+1)) l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  obtain ⟨m,hm,hm₁⟩ := BoundedMeans.exists_tolerance (l := l) (p := fun i ε => ∀ j, |f (x i j)| ≤ ε*√(N i)) hmax
    (fun i ε ε' h h₁ j => (h₁ j).trans (mul_le_mul_of_nonneg_right h (sqrt_nonneg _))) hz (.of_forall fun i => by positivity)
  refine tendsto_weak_gaussian fun t => ?_
  let b := t^2*((v:ℝ)+1)
  have hr : Tendsto (fun i => error (N i) (2*abs t*m i) b) l (𝓝 0) := by
    have h₁ : Tendsto (fun i => 8/(N i:ℝ)) l (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat 8).comp hN
    have h₂ := (h₁.add (((hm.const_mul (2*|t|)).const_mul 2).mul_const b)).mul_const (exp (18*b))
    simpa [error] using h₂
  have hd : Tendsto (fun i => 2*abs t*m i) l (𝓝 0) := by simpa using hm.const_mul (2*|t|)
  have key : ∀ᶠ i in l, laplace (law (Q i) (((measurable_atMeasure hf).sub_const (empirical f (x i))).const_mul √(N i))) t = ENNReal.ofReal (transform (Q i) (x i) f t) ∧
      |transform (Q i) (x i) f t-exp (t^2*varianceRow (x i) f/2)| ≤ error (N i) (2*abs t*m i) b := by
    filter_upwards [hQ,hm₁,hN.eventually_gt_atTop 0,hd.eventually_le_const (show (0:ℝ) < 1/6 by norm_num),hv.eventually_le_const (lt_add_one (v:ℝ))] with i h₁ h₂ h₃ h₄ h₅
    have hs : √(N i:ℝ) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have he : Q i = bayesianBootstrap (x i) ⟨0,h₃⟩ := h₁.unique (isDirichletProcess_bootstrap _ _)
    have hm₂ : m i*√(N i)/√(N i) = m i := mul_div_cancel_right₀ _ hs
    constructor
    · have hi : Integrable (tilt (x i) f t) (Q i) := by rw [he]; exact bootstrap_integrable _ _ hf h₂ t
      change ∫⁻ y, expo t y ∂(Q i).map _ = _
      rw [lintegral_map (expo_measurable t) (((measurable_atMeasure hf).sub_const _).const_mul _),transform,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
      exact lintegral_congr fun p => congrArg ENNReal.ofReal (congrArg exp (mul_assoc t _ _).symm)
    · have h :=
        abs_transform_le_error (x i) ⟨0,h₃⟩ hf (T := |t|) (t := t) (b := b) h₂ le_rfl
          (by rw [hm₂]; exact h₄) (mul_le_mul_of_nonneg_left h₅ (sq_nonneg t))
      rw [hm₂,← he] at h
      exact h
  have ht : Tendsto (fun i => transform (Q i) (x i) f t) l (𝓝 (exp ((v:ℝ)*t^2/2))) := by
    have h₁ : Tendsto (fun i => exp (t^2*varianceRow (x i) f/2)) l (𝓝 (exp ((v:ℝ)*t^2/2))) := by
      rw [mul_comm (v:ℝ)]
      exact (continuous_exp.tendsto _).comp ((hv.const_mul _).div_const _)
    have h₂ := squeeze_zero_norm' (key.mono fun i h => by rw [Real.norm_eq_abs]; exact h.2) hr
    simpa using h₂.add h₁
  exact (ENNReal.tendsto_ofReal ht).congr' (key.mono fun i h => h.1.symm)

end NonparametricBayes.OneStep

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.TaylorIncrements
public import NonparametricBayes.Mixture.LogRadius
public import NonparametricBayes.Mixture.GaussianSmoothing

/-! # Gaussian mixtures with logarithmic support radius
GV (2017), Lemma 9.11, pp. 241–244. A finite collection of
directional Taylor coefficients suffices. The separate tail
condition after (9.10) implies the exponential moment used here.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace NonparametricBayes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {p L : X → ℝ} {m : ℕ} {D : Fin m → X → ℝ} {β c b τ : ℝ}

theorem TaylorGrowth.supportedApproximation_gaussian_mixtures
    (h : TaylorGrowth p L m D β c) (hm : (m:ℝ) ≤ β) (hβ : 0 < β) (hc : 0 < c)
    (hp : IsUnitDensity volume p) (hn : ∀ x, 0 ≤ p x)
    (hd : TaylorMoments volume p L m D β)
    (hb : 0 < b) (ht : 0 < τ) (hi : Integrable (fun x => exp (b*‖x‖^τ)*p x)) :
    SupportedApproximation volume gaussianSmoother p
      (fun s => Metric.closedBall 0 ((2*β/b)^τ⁻¹*(-log s)^τ⁻¹)) β := by
  obtain ⟨δ,hδ,h₁,h₂⟩ := exists_gaussian_direction_weight (stdGaussian X) hc hβ
  have hT : 0 ≤ ∫ x, exp (b*‖x‖^τ)*p x :=
    integral_nonneg fun _ => mul_nonneg (exp_pos _).le (hn _)
  refine gaussian_supported_approximation hp hn hβ hδ hd.2.1 hd.2.2.1
    (h.directionalTaylor_directional hc hd.2.1 h₁) (h.shift_control hc hβ hm hd h₂) hT ?_
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,self_mem_nhdsWithin] with s hs' hs₀
  exact ⟨measurableSet_closedBall,log_radius_mass_le hp hb ht hβ hi ⟨hs₀,hs'.le⟩
    measurableSet_closedBall (Subset.rfl)⟩

theorem TaylorGrowth.gaussian_mixtures_of_tail
    (h : TaylorGrowth p L m D β c) (hm : (m:ℝ) ≤ β) (hβ : 0 < β) (hc : 0 < c)
    (hp : IsUnitDensity volume p) (hn : ∀ x, 0 ≤ p x)
    (hd : TaylorMoments volume p L m D β)
    {a C : ℝ} (hb : 0 < b) (ht : 0 < τ) (hC : 0 ≤ C)
    (hi : ∀ᵐ x ∂(volume : Measure X), a < ‖x‖ → p x ≤ C*exp (-b*‖x‖^τ)) :
    ∃ A : ℝ, 0 < A ∧ SupportedApproximation volume gaussianSmoother p
      (fun s => Metric.closedBall 0 (A*(-log s)^τ⁻¹)) β :=
  ⟨(2*β/(b/2))^τ⁻¹,by positivity,
    h.supportedApproximation_gaussian_mixtures hm hβ hc hp hn hd (half_pos hb) ht
      (hp.integrable_exp_two_mul_norm hb hC ht hi)⟩

end NonparametricBayes

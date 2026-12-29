/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local limits of posterior laws from likelihood ratios
This is the general argument for a parametric Bernstein–von Mises theorem from the behavior of the likelihood ratio on a fixed data sequence. The prior is any finite measure that has a density near the true value, and this density is positive and continuous there. The likelihood ratio converges at every local parameter, has a Gaussian bound in a small ball, and is negligible outside the ball. Then posterior means of bounded functions converge if the functions converge at every local parameter.
-/
@[expose] public section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.LocalPosterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_gauss {c : ℝ} (hc : 0 < c) : Integrable fun v : E => Real.exp (-c*‖v‖^2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (c : ℂ)) (by rwa [Complex.ofReal_re]) 0 0).norm
  refine h.congr (ae_of_all _ fun v => ?_)
  change ‖Complex.exp (-(c : ℂ)*(‖v‖ : ℂ)^2+0*((inner ℝ (0 : E) v : ℝ) : ℂ))‖ = Real.exp (-c*‖v‖^2)
  rw [Complex.norm_exp,zero_mul,add_zero]
  congr 1
  norm_cast

theorem tendsto_power_decay (k : ℕ) {a : ℝ} (ha : 0 < a) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => r n^k*Real.exp (-a*r n^2)) atTop (𝓝 0) := by
  have h₁ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (hr.const_mul_atTop ha)).const_mul ((a^k)⁻¹)
  rw [mul_zero] at h₁
  refine squeeze_zero' ((hr.eventually_ge_atTop 0).mono fun n hn => by positivity) ((hr.eventually_ge_atTop 1).mono fun n hn => ?_) h₁
  have e : (a^k)⁻¹*((a*r n)^k*Real.exp (-(a*r n))) = r n^k*Real.exp (-(a*r n)) := by rw [mul_pow]; field_simp
  change _ ≤ (a^k)⁻¹*((a*r n)^k*Real.exp (-(a*r n)))
  rw [e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : r n ≤ r n^2 := by nlinarith
  nlinarith

/-- The substitution of the local parameter. -/
theorem rescale_eq (G : E → ℝ) (m : E) {r : ℝ} (hr : 0 < r) : ∫ h, G (m+r⁻¹ • h) =
    r^finrank ℝ E*∫ β, G β := by
  have h₁ := Measure.integral_comp_smul (volume : Measure E) (fun y => G (m+y)) r⁻¹
  rw [integral_add_left_eq_self G m,inv_pow,inv_inv,abs_of_pos (by positivity),smul_eq_mul] at h₁
  exact h₁

variable {Pi : Measure E} [IsFiniteMeasure Pi] {β₀ : E} {p : E → ℝ≥0} {ε₀ ε c C : ℝ} {r δ : ℕ → ℝ} {m : ℕ → E} {Λ : ℕ → E → ℝ} {g : E → ℝ}

/-- The conditions on the prior, the centering, and the likelihood ratios. -/
structure Shape (Pi : Measure E) (β₀ : E) (p : E → ℝ≥0) (ε₀ ε c C : ℝ) (r δ : ℕ → ℝ) (m : ℕ → E) (Λ : ℕ → E → ℝ) (g : E → ℝ) : Prop where
  radius_pos : 0 < ε₀
  density : Pi.restrict (ball β₀ ε₀) = (volume.restrict (ball β₀ ε₀)).withDensity fun β => (p β : ℝ≥0∞)
  measurable_density : Measurable p
  continuous_density : ContinuousAt p β₀
  positive_density : 0 < p β₀
  rate : Tendsto r atTop atTop
  center : Tendsto m atTop (𝓝 β₀)
  nonneg : ∀ n β, 0 ≤ Λ n β
  measurable : ∀ n, Measurable (Λ n)
  pointwise : ∀ h, Tendsto (fun n => Λ n (m n+(r n)⁻¹ • h)) atTop (𝓝 (g h))
  ball_pos : 0 < ε
  decay_pos : 0 < c
  inside : ∀ᶠ n in atTop, ∀ v, ‖v‖ ≤ ε → Λ n (m n+v) ≤ C*Real.exp (-c*(r n*‖v‖)^2)
  outside : ∀ᶠ n in atTop, ∀ v, ε < ‖v‖ → Λ n (m n+v) ≤ δ n
  small : Tendsto (fun n => r n^finrank ℝ E*δ n) atTop (𝓝 0)

/-- The limit of the integral of a bounded function and the likelihood ratio, scaled by the rate. -/
theorem Shape.tendsto_numerator (S : Shape Pi β₀ p ε₀ ε c C r δ m Λ g) {φ : ℕ → E → ℝ} {φ₀ : E → ℝ}
    (hφm : ∀ n, Measurable (φ n)) (hφ : ∀ n β, |φ n β| ≤ 1)
      (hφ₀ : ∀ h, Tendsto (fun n => φ n (m n+(r n)⁻¹ • h)) atTop (𝓝 (φ₀ h))) :
    Tendsto (fun n => r n^finrank ℝ E*∫ β, φ n β*Λ n β ∂Pi) atTop (𝓝 (p β₀*∫ h, φ₀ h*g h)) := by
  have hc := S.decay_pos
  obtain ⟨η,hη,hpη⟩ := Metric.eventually_nhds_iff.mp (S.continuous_density.eventually (gt_mem_nhds (lt_add_of_pos_right (p β₀) one_pos)))
  obtain ⟨e,he⟩ : ∃ e, e = min ε (min (ε₀/2) (η/2)) := ⟨_,rfl⟩
  have he₀ : 0 < e := by rw [he]; exact lt_min S.ball_pos (lt_min (half_pos S.radius_pos) (half_pos hη))
  have he₁ : e ≤ ε := by rw [he]; exact min_le_left _ _
  have he₂ : e ≤ ε₀/2 := by rw [he]; exact (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : e ≤ η/2 := by rw [he]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcenter := Metric.tendsto_atTop'.mp S.center e he₀
  have hcenter' : ∀ᶠ n in atTop, dist (m n) β₀ < e := by
    obtain ⟨N,hN⟩ := hcenter
    exact (eventually_gt_atTop N).mono hN
  have hF (n : ℕ) : Measurable fun β => φ n β*Λ n β := (hφm n).mul (S.measurable n)
  -- the part outside a small ball
  have h₁ : Tendsto (fun n => r n^finrank ℝ E*∫ β in (closedBall (m n) e)ᶜ, φ n β*Λ n β ∂Pi) atTop (𝓝 0) := by
    have t₁ :=
        ((tendsto_power_decay (finrank ℝ E) (mul_pos hc (pow_pos he₀ 2)) S.rate).const_mul |C|).add
          S.small.abs
    have t₂ := t₁.mul_const (Pi.real univ)
    rw [mul_zero,abs_zero,add_zero,zero_mul] at t₂
    refine squeeze_zero_norm' ?_ t₂
    filter_upwards [S.inside,S.outside,S.rate.eventually_gt_atTop 0] with n hi ho hrn
    have b (β : E) (hβ : β ∈ (closedBall (m n) e)ᶜ) : ‖φ n β*Λ n β‖ ≤ abs C*Real.exp (-(c*e^2)*r n^2)+|δ n| := by
      have hv : e < ‖β-m n‖ := by rwa [mem_compl_iff,mem_closedBall,not_le,dist_eq_norm] at hβ
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (S.nonneg n β)]
      refine (mul_le_of_le_one_left (S.nonneg n β) (hφ n β)).trans ?_
      have hβ' : m n+(β-m n) = β := by abel
      rcases le_or_gt ‖β-m n‖ ε with h | h
      · have h₂ := hi (β-m n) h
        rw [hβ'] at h₂
        have h₃ : Real.exp (-c*(r n*‖β-m n‖)^2) ≤ Real.exp (-(c*e^2)*r n^2) := by
          refine Real.exp_le_exp.mpr ?_
          have h₄ : (r n*e)^2 ≤ (r n*‖β-m n‖)^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hv.le hrn.le) 2
          have h₅ := mul_le_mul_of_nonneg_left h₄ hc.le
          calc _ = -(c*(r n*‖β-m n‖)^2) := by ring
            _ ≤ -(c*(r n*e)^2) := neg_le_neg h₅
            _ = _ := by ring
        have h₄ := mul_le_mul (le_abs_self C) h₃ (Real.exp_pos _).le (abs_nonneg C)
        exact h₂.trans (h₄.trans (le_add_of_nonneg_right (abs_nonneg _)))
      · have h₂ := ho (β-m n) h
        rw [hβ'] at h₂
        exact (h₂.trans (le_abs_self _)).trans (le_add_of_nonneg_left (by positivity))
    have h₂ := norm_setIntegral_le_of_norm_le_const (measure_lt_top Pi (closedBall (m n) e)ᶜ) b
    have h₃ : Pi.real (closedBall (m n) e)ᶜ ≤ Pi.real univ := measureReal_mono (subset_univ _)
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ r n^finrank ℝ E)]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq ?_
    change _ = (abs C*(r n^finrank ℝ E*Real.exp (-(c*e^2)*r n^2))+|r n^finrank ℝ E*δ n|)*Pi.real univ
    rw [abs_mul,abs_of_pos (by positivity : 0 < r n^finrank ℝ E)]
    ring
  -- the part in the small ball
  have h₂ : Tendsto (fun n => ∫ h, (closedBall (m n) e).indicator (fun β => (p β : ℝ)*(φ n β*Λ n β)) (m n+(r n)⁻¹ • h)) atTop (𝓝 (∫ h, (p β₀ : ℝ)*(φ₀ h*g h))) := by
    have hdom : Integrable fun h : E => ((p β₀ : ℝ)+1)*(abs C*Real.exp (-c*‖h‖^2)) := ((integrable_gauss hc).const_mul _).const_mul _
    have hloc (h : E) : Tendsto (fun n => (r n)⁻¹ • h) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp S.rate).smul_const h
      rwa [zero_smul] at this
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => ?_) ?_ hdom (ae_of_all _ fun h => ?_)
    · have m₁ : Measurable fun β => (p β : ℝ)*(φ n β*Λ n β) := S.measurable_density.coe_nnreal_real.mul (hF n)
      exact ((m₁.indicator measurableSet_closedBall).comp (measurable_const.add (measurable_id.const_smul _))).aestronglyMeasurable
    · filter_upwards [S.inside,hcenter',S.rate.eventually_gt_atTop 0] with n hi hn hrn
      refine ae_of_all _ fun h => ?_
      by_cases hb : m n+(r n)⁻¹ • h ∈ closedBall (m n) e
      · rw [indicator_of_mem hb]
        have hv : ‖(r n)⁻¹ • h‖ ≤ e := by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left] at hb
        have k₁ := hi _ (hv.trans he₁)
        have k₂ : r n*‖(r n)⁻¹ • h‖ = ‖h‖ := by rw [norm_smul,norm_inv,Real.norm_of_nonneg hrn.le,mul_inv_cancel_left₀ hrn.ne']
        rw [k₂] at k₁
        have k₃ : (p (m n+(r n)⁻¹ • h) : ℝ) ≤ p β₀+1 := by
          have : dist (m n+(r n)⁻¹ • h) β₀ < η := by
            have h₃ := dist_triangle (m n+(r n)⁻¹ • h) (m n) β₀
            rw [mem_closedBall] at hb
            linarith
          exact_mod_cast (hpη this).le
        rw [norm_mul,Real.norm_of_nonneg (NNReal.coe_nonneg _),norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (S.nonneg n _)]
        refine mul_le_mul k₃ ((mul_le_of_le_one_left (S.nonneg n _) (hφ n _)).trans (k₁.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))) (mul_nonneg (abs_nonneg _) (S.nonneg n _)) (by positivity)
      · rw [indicator_of_notMem hb,norm_zero]
        positivity
    · have k₁ : Tendsto (fun n => m n+(r n)⁻¹ • h) atTop (𝓝 β₀) := by
        have := S.center.add (hloc h)
        rwa [add_zero] at this
      have k₂ : Tendsto (fun n => (p (m n+(r n)⁻¹ • h) : ℝ)) atTop (𝓝 (p β₀)) := (NNReal.continuous_coe.tendsto _).comp (S.continuous_density.tendsto.comp k₁)
      refine (k₂.mul ((hφ₀ h).mul (S.pointwise h))).congr' ?_
      have k₃ : ∀ᶠ n in atTop, ‖(r n)⁻¹ • h‖ < e := by
        have := (hloc h).norm
        rw [norm_zero] at this
        exact this.eventually (gt_mem_nhds he₀)
      filter_upwards [k₃] with n hn
      rw [indicator_of_mem]
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact hn.le
  rw [integral_const_mul] at h₂
  have h₃ := h₂.add h₁
  rw [add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [S.inside,S.outside,hcenter',S.rate.eventually_gt_atTop 0] with n hi ho hn hrn
  have hint : Integrable (fun β => φ n β*Λ n β) Pi := by
    refine Integrable.of_bound (hF n).aestronglyMeasurable (|C|+|δ n|) (ae_of_all _ fun β => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (S.nonneg n β)]
    refine (mul_le_of_le_one_left (S.nonneg n β) (hφ n β)).trans ?_
    have hβ' : m n+(β-m n) = β := by abel
    rcases le_or_gt ‖β-m n‖ ε with h | h
    · have k₁ := hi (β-m n) h
      rw [hβ'] at k₁
      have k₀ : 0 ≤ c*(r n*‖β-m n‖)^2 := by positivity
      have k₂ : Real.exp (-c*(r n*‖β-m n‖)^2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have k₃ := mul_le_mul (le_abs_self C) k₂ (Real.exp_pos _).le (abs_nonneg C)
      linarith [abs_nonneg (δ n)]
    · have k₁ := ho (β-m n) h
      rw [hβ'] at k₁
      linarith [abs_nonneg C,le_abs_self (δ n)]
  have hsub : closedBall (m n) e ⊆ ball β₀ ε₀ := fun β hβ => by
    rw [mem_closedBall] at hβ
    rw [mem_ball]
    linarith [dist_triangle β (m n) β₀]
  have k₁ : ∫ β in closedBall (m n) e, φ n β*Λ n β ∂Pi = ∫ β in closedBall (m n) e, (p β : ℝ)*(φ n β*Λ n β) := by
    have e₁ : Pi.restrict (closedBall (m n) e) = (volume.withDensity fun β => (p β : ℝ≥0∞)).restrict (closedBall (m n) e) := by
      have h₄ := congrArg (fun μ : Measure E => μ.restrict (closedBall (m n) e)) S.density
      rwa [Measure.restrict_restrict_of_subset hsub,← restrict_withDensity measurableSet_ball,Measure.restrict_restrict_of_subset hsub] at h₄
    rw [e₁,setIntegral_withDensity_eq_setIntegral_smul S.measurable_density _ measurableSet_closedBall]
    rfl
  rw [rescale_eq _ (m n) hrn,integral_indicator measurableSet_closedBall,← k₁,← mul_add,
      integral_add_compl measurableSet_closedBall hint]

/-- Posterior means of bounded functions converge to the mean under the density proportional to g. -/
theorem Shape.tendsto_posterior_mean (S : Shape Pi β₀ p ε₀ ε c C r δ m Λ g) (hg : 0 < ∫ h, g h)
    {φ : ℕ → E → ℝ} {φ₀ : E → ℝ} (hφm : ∀ n, Measurable (φ n)) (hφ : ∀ n β, |φ n β| ≤ 1)
      (hφ₀ : ∀ h, Tendsto (fun n => φ n (m n+(r n)⁻¹ • h)) atTop (𝓝 (φ₀ h))) :
    Tendsto (fun n => (∫ β, φ n β*Λ n β ∂Pi)/∫ β, Λ n β ∂Pi) atTop (𝓝 ((∫ h, φ₀ h*g h)/∫ h, g h)) := by
  have h₁ := S.tendsto_numerator hφm hφ hφ₀
  have h₂ :=
      S.tendsto_numerator (φ := fun _ _ => 1) (φ₀ := fun _ => 1) (fun _ => measurable_const)
        (fun _ _ => abs_one.le) fun _ => tendsto_const_nhds
  simp only [one_mul] at h₂
  have hp : (0 : ℝ) < p β₀ := by exact_mod_cast S.positive_density
  have h₃ := h₁.div h₂ (mul_pos hp hg).ne'
  rw [mul_div_mul_left _ _ hp.ne'] at h₃
  refine h₃.congr' ((S.rate.eventually_gt_atTop 0).mono fun n hn => ?_)
  exact mul_div_mul_left _ _ (pow_pos hn _).ne'

end NonparametricBayes.LocalPosterior
end

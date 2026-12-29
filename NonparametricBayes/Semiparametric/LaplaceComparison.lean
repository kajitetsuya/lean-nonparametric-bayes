/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SteinTheorem
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Stein's method and the integrated likelihood
Rosa (2026), arXiv:2609.37939v1, Section 2.2, PDF p. 6–8. The heuristic argument of the paper studies the Laplace transform of the posterior law of the scaled functional, as the proofs with an integrated likelihood do. With a cutoff, the same integration by parts gives a differential inequality for the Laplace transform. The two main terms are the same as in Stein's method. The boundary term has the weight `exp (t*Z)`. It is bounded on the support of the cutoff for each sample, but the bound may grow with the sample size. In Stein's method the weight is at most a constant that depends on the variance only. The second main term has the factor `t`, so the inequality is uniform on bounded sets of `t` only. This file stops at the inequality.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.LaplaceComparison
open VectorFields SteinTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]

/-- The Laplace transform of the scaled functional under the posterior law with the cutoff. -/
def laplace (P₀ : Measure M) (l Φ χ : M → ℝ) (N ψ t : ℝ) : ℝ := ∫ x, χ x*Real.exp (t*(√N*(Φ x-ψ))) ∂posterior P₀ l

/-- The boundary term of the argument with the Laplace transform. -/
def tilted (P₀ : Measure M) (V : ∀ x : M, TangentSpace I x) (l Φ χ : M → ℝ) (N ψ t : ℝ) : ℝ := ∫ x, Real.exp (t*(√N*(Φ x-ψ)))*abs (along V χ x) ∂posterior P₀ l

variable {P₀ : Measure M} {V : ∀ x : M, TangentSpace I x} {δ l Φ χ : M → ℝ} {N σ ψ : ℝ} [IsManifold I 1 M] [OpensMeasurableSpace M]

omit [ChartedSpace H M] [IsManifold I 1 M] in
theorem hasDerivAt_weighted {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {Z : M → ℝ} (hZ : Continuous Z) (hχ : Continuous χ) (hc : HasCompactSupport χ) (h₀ : ∀ x, 0 ≤ χ x) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, χ x*Real.exp (s*Z x) ∂μ) (∫ x, χ x*(Z x*Real.exp (t*Z x)) ∂μ) t := by
  have hi {g : M → ℝ} (hg : Continuous g) : Integrable (fun x => χ x*g x) μ := (hχ.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hF (s : ℝ) : Continuous fun x => Real.exp (s*Z x) := Real.continuous_exp.comp (continuous_const.mul hZ)
  have hB : Integrable (fun x => χ x*(abs (Z x)*Real.exp ((abs t+1)*abs (Z x)))) μ := hi (hZ.abs.mul (Real.continuous_exp.comp (continuous_const.mul hZ.abs)))
  have h₁ : ∀ x, ∀ s ∈ Metric.ball t 1, ‖χ x*(Z x*Real.exp (s*Z x))‖ ≤ χ x*(abs (Z x)*Real.exp ((abs t+1)*abs (Z x))) := fun x s hs => by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (h₀ x),abs_of_pos (Real.exp_pos _)]
    have h₁ : abs s ≤ abs t+1 := by
      have h₂ : abs (s-t) < 1 := by simpa [Real.dist_eq] using hs
      linarith [abs_sub_abs_le_abs_sub s t]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)) (h₀ x)
    calc s*Z x ≤ abs (s*Z x) := le_abs_self _
      _ = abs s*abs (Z x) := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have h₂ : ∀ x, ∀ s ∈ Metric.ball t 1, HasDerivAt (fun s => χ x*Real.exp (s*Z x)) (χ x*(Z x*Real.exp (s*Z x))) s := fun x s _ => by
    have h₃ : HasDerivAt (fun s => s*Z x) (Z x) s := by simpa using (hasDerivAt_id s).mul_const (Z x)
    have h₄ := (h₃.exp).const_mul (χ x)
    rwa [mul_comm (Real.exp _)] at h₄
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos) (Eventually.of_forall fun s => (hi (hF s)).aestronglyMeasurable) (hi (hF t)) (hi (hZ.mul (hF t))).aestronglyMeasurable (ae_of_all _ h₁) hB (ae_of_all _ h₂)).2

/-- **The differential inequality for the Laplace transform.** The main terms are those of Theorem 1 of the paper. -/
theorem abs_deriv_laplace_le_sqrt (h : Setting P₀ V δ l Φ χ) (hN : 0 < N) (σ ψ t : ℝ) :
    abs (deriv (laplace P₀ l Φ χ N ψ) t-σ^2*t*laplace P₀ l Φ χ N ψ t) ≤
      (√N*supOn χ (fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x)+abs t*supOn χ fun x => σ^2-along V Φ x)*laplace P₀ l Φ χ N ψ t+(√N)⁻¹*tilted P₀ V l Φ χ N ψ t := by
  have := h.proper.isProbabilityMeasure
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have hs₂ : (√N)⁻¹ = √N*N⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hN.ne',inv_mul_eq_iff_eq_mul₀ hs.ne',Real.mul_self_sqrt hN.le]
  have c₁ := continuous_along h.field h.likelihood
  have c₂ := continuous_along h.field h.functional
  have c₃ := continuous_along h.field h.cutoff
  have cZ : Continuous fun x => √N*(Φ x-ψ) := continuous_const.mul (h.functional.continuous.sub continuous_const)
  have hi {g : M → ℝ} (hg : Continuous g) : Integrable (fun x => χ x*g x) (posterior P₀ l) := (h.cutoff.continuous.mul hg).integrable_of_hasCompactSupport h.compact.mul_right
  have hb : HasCompactSupport (along V χ) := h.compact.mono' fun x hx => by_contra fun h₁ => hx (along_support x h₁)
  have hexp (z : ℝ) : HasDerivAt (fun y => Real.exp (t*y)) (t*Real.exp (t*z)) z := by
    have h₁ : HasDerivAt (fun y => t*y) t z := by simpa using (hasDerivAt_id z).const_mul t
    simpa [mul_comm] using h₁.exp
  have hp := h.parts_eq_zero hN ψ hexp (by fun_prop)
  have cA : Continuous fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x := ((h.functional.continuous.add (continuous_const.mul c₁)).sub continuous_const).add (continuous_const.mul h.divergence.continuous)
  have cS : Continuous fun x => σ^2-along V Φ x := continuous_const.sub c₂
  have hD : deriv (laplace P₀ l Φ χ N ψ) t = ∫ x, χ x*(√N*(Φ x-ψ)*Real.exp (t*(√N*(Φ x-ψ)))) ∂posterior P₀ l := (hasDerivAt_weighted cZ h.cutoff.continuous h.compact h.nonneg t).deriv
  rw [hD,laplace,tilted]
  set Z : M → ℝ := fun x => √N*(Φ x-ψ) with hZ
  have cE : Continuous fun x => Real.exp (t*Z x) := Real.continuous_exp.comp (continuous_const.mul cZ)
  set A₂ := supOn χ fun x => Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x
  set A₃ := supOn χ fun x => σ^2-along V Φ x
  have i₁ : Integrable (fun x => χ x*(Z x*Real.exp (t*Z x))) (posterior P₀ l) := hi (cZ.mul cE)
  have i₂ : Integrable (fun x => χ x*Real.exp (t*Z x)) (posterior P₀ l) := hi cE
  have i₃ : Integrable (fun x => χ x*(t*Real.exp (t*Z x)*along V Φ x+Real.exp (t*Z x)*((√N)⁻¹*(δ x+along V l x)))+Real.exp (t*Z x)*((√N)⁻¹*along V χ x)) (posterior P₀ l) :=
    (hi (((continuous_const.mul cE).mul c₂).add (cE.mul (continuous_const.mul (h.divergence.continuous.add c₁))))).add ((cE.mul (continuous_const.mul c₃)).integrable_of_hasCompactSupport hb.mul_left.mul_left)
  have i₄ : Integrable (fun x => Real.exp (t*Z x)*abs (along V χ x)) (posterior P₀ l) := (cE.mul c₃.abs).integrable_of_hasCompactSupport (hb.comp_left abs_zero).mul_left
  have h₁ : ∫ x, χ x*(Z x*Real.exp (t*Z x)) ∂posterior P₀ l-σ^2*t*∫ x, χ x*Real.exp (t*Z x) ∂posterior P₀ l
      = ∫ x, (χ x*(Z x*Real.exp (t*Z x))-σ^2*t*(χ x*Real.exp (t*Z x))+(χ x*(t*Real.exp (t*Z x)*along V Φ x+Real.exp (t*Z x)*((√N)⁻¹*(δ x+along V l x)))+Real.exp (t*Z x)*((√N)⁻¹*along V χ x))) ∂posterior P₀ l := by
    have a₁ := integral_add (i₁.sub (i₂.const_mul (σ^2*t))) i₃
    have a₂ := integral_sub i₁ (i₂.const_mul (σ^2*t))
    have a₃ : ∫ x, σ^2*t*(χ x*Real.exp (t*Z x)) ∂posterior P₀ l = σ^2*t*∫ x, χ x*Real.exp (t*Z x) ∂posterior P₀ l := integral_const_mul _ _
    exact ((a₁.trans (congrArg₂ (·+·) (a₂.trans (congrArg _ a₃)) hp)).trans (add_zero _)).symm
  rw [h₁,← integral_const_mul,← integral_const_mul,← integral_add (i₂.const_mul _) (i₄.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono ((i₁.sub (i₂.const_mul _)).add i₃).abs ((i₂.const_mul _).add (i₄.const_mul _)) fun x => ?_)
  have h₂ : χ x*(Z x*Real.exp (t*Z x))-σ^2*t*(χ x*Real.exp (t*Z x))+(χ x*(t*Real.exp (t*Z x)*along V Φ x+Real.exp (t*Z x)*((√N)⁻¹*(δ x+along V l x)))+Real.exp (t*Z x)*((√N)⁻¹*along V χ x))
      = Real.exp (t*Z x)*(√N*(χ x*(Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x))-t*(χ x*(σ^2-along V Φ x))+(√N)⁻¹*along V χ x) := by
    rw [hs₂,hZ]
    ring
  have k₁ := le_supOn h.compact h.nonneg cA x
  have k₂ := le_supOn h.compact h.nonneg cS x
  change abs (_) ≤ (√N*A₂+abs t*A₃)*(χ x*Real.exp (t*Z x))+(√N)⁻¹*(Real.exp (t*Z x)*abs (along V χ x))
  rw [h₂,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h₃ : abs (√N*(χ x*(Φ x+N⁻¹*along V l x-ψ+N⁻¹*δ x))-t*(χ x*(σ^2-along V Φ x))+(√N)⁻¹*along V χ x) ≤ √N*(χ x*A₂)+abs t*(χ x*A₃)+(√N)⁻¹*abs (along V χ x) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) (le_of_eq ?_))
    · rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (h.nonneg x)]
      exact mul_le_mul_of_nonneg_left k₁ hs.le
    · rw [abs_mul,abs_mul,abs_of_nonneg (h.nonneg x)]
      exact mul_le_mul_of_nonneg_left k₂ (abs_nonneg t)
    · rw [abs_mul,abs_of_pos (inv_pos.mpr hs)]
  calc _ ≤ Real.exp (t*Z x)*(√N*(χ x*A₂)+abs t*(χ x*A₃)+(√N)⁻¹*abs (along V χ x)) := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    _ = _ := by ring

end NonparametricBayes.LaplaceComparison
end

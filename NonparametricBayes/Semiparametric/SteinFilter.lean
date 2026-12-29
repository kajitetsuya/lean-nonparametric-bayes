/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SteinTheorem

/-! # Limits of posterior laws of functionals along any filter
A generalization of the sequential theorems in `SteinTheorem`. The index is any type with a filter, and the scale is any
eventually positive real number in place of the sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.SteinTheorem

open VectorFields TestFunctions

theorem tendsto_of_terms_filter {ι : Type*} {L : Filter ι} {X : ι → Type*} [∀ n, MeasurableSpace (X n)] {Q : ∀ n, Measure (X n)} {D a b c d : ∀ n, X n → ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ n in L, ∀ᵐ x ∂Q n, D n x ≤ 4*(a n x+s*b n x+s*c n x+s^2*d n x))
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < a n x}) L (𝓝 0)) (hb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < b n x}) L (𝓝 0))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < c n x}) L (𝓝 0)) (hd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < d n x}) L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < D n x}) L (𝓝 0) := by
  have h₁ := (((ha (ε/16) (by positivity)).add (hb (s⁻¹*(ε/16)) (by positivity))).add (hc (s⁻¹*(ε/16)) (by positivity))).add (hd ((s^2)⁻¹*(ε/16)) (by positivity))
  simp only [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _))
  filter_upwards [hn] with x hx h₂
  by_contra h₃
  have h₄ := not_or.mp h₃
  have h₅ := not_or.mp h₄.1
  have h₆ := not_or.mp h₅.1
  have k₁ : a n x ≤ ε/16 := not_lt.mp h₆.1
  have k₂ : s*b n x ≤ ε/16 := (le_inv_mul_iff₀ hs).mp (not_lt.mp h₆.2)
  have k₃ : s*c n x ≤ ε/16 := (le_inv_mul_iff₀ hs).mp (not_lt.mp h₅.2)
  have k₄ : s^2*d n x ≤ ε/16 := (le_inv_mul_iff₀ (by positivity)).mp (not_lt.mp h₄.2)
  have h₇ : ε < D n x := h₂
  linarith

section Limits
variable {ι : Type*} {L : Filter ι} {N : ι → ℝ} {E : ι → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] {H : ι → Type*} [∀ n, TopologicalSpace (H n)] {I : ∀ n, ModelWithCorners ℝ (E n) (H n)} {M : ι → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace (H n) (M n)]
  [∀ n, MeasurableSpace (M n)] [∀ n, IsManifold (I n) 1 (M n)] [∀ n, OpensMeasurableSpace (M n)] {X : ι → Type*} [∀ n, MeasurableSpace (X n)] {Q : ∀ n, Measure (X n)}
  {P₀ : ∀ n, Measure (M n)} {V : ∀ n, X n → ∀ x : M n, TangentSpace (I n) x} {δ l Φ χ : ∀ n, X n → M n → ℝ} {ψ : ∀ n, X n → ℝ} {σ : ℝ}

/-- A version of `tendsto_one` along any filter, with any scale. The model, the parameter space, and the prior measure may depend on the index, and all functions and the field may also depend on the data. -/
theorem tendsto_one_filter (hN : ∀ᶠ n in L, 0 < N n) (h : ∀ n, ∀ᵐ x ∂Q n, Setting (P₀ n) (V n x) (δ n x) (l n x) (Φ n x) (χ n x)) (hσ : 0 < σ)
    (h₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < outside (P₀ n) (l n x) (χ n x)}) L (𝓝 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < boundary (P₀ n) (V n x) (l n x) (χ n x)/√(N n : ℝ)}) L (𝓝 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < √(N n : ℝ)*supOn (χ n x) fun θ => Φ n x θ+(N n : ℝ)⁻¹*along (V n x) (l n x) θ-ψ n x+(N n : ℝ)⁻¹*δ n x θ}) L (𝓝 0))
    (h₃ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < supOn (χ n x) fun θ => σ^2-along (V n x) (Φ n x) θ}) L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < gap ((posterior (P₀ n) (l n x)).map fun θ => √(N n : ℝ)*(Φ n x θ-ψ n x)) (gaussianReal 0 (Real.toNNReal (σ^2)))}) L (𝓝 0) := by
  refine tendsto_of_terms_filter (inv_pos.mpr hσ) ?_ h₀ h₁ h₂ h₃ hε
  filter_upwards [hN] with n hn
  filter_upwards [h n] with x hx
  refine (hx.gap_posterior_gaussian_le (hn) hσ (ψ n x)).trans (le_of_eq ?_)
  rw [inv_pow]
  ring

/-- A version of `bernstein_von_mises_corrected` along any filter, for the functional minus the scaled divergence. -/
theorem tendsto_corrected_filter (hN : ∀ᶠ n in L, 0 < N n) (h : ∀ n, ∀ᵐ x ∂Q n, Setting (P₀ n) (V n x) (δ n x) (l n x) (Φ n x) (χ n x)) (hδ : ∀ n, ∀ᵐ x ∂Q n, ContMDiff (I n) 𝓘(ℝ,ℝ) 1 (δ n x)) (hσ : 0 < σ)
    (h₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < outside (P₀ n) (l n x) (χ n x)}) L (𝓝 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < boundary (P₀ n) (V n x) (l n x) (χ n x)/√(N n : ℝ)}) L (𝓝 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < √(N n : ℝ)*supOn (χ n x) fun θ => Φ n x θ+(N n : ℝ)⁻¹*along (V n x) (l n x) θ-ψ n x}) L (𝓝 0))
    (h₃ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < supOn (χ n x) fun θ => σ^2-along (V n x) (Φ n x) θ+(N n : ℝ)⁻¹*along (V n x) (δ n x) θ}) L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < gap ((posterior (P₀ n) (l n x)).map fun θ => √(N n : ℝ)*(Φ n x θ-(N n : ℝ)⁻¹*δ n x θ-ψ n x)) (gaussianReal 0 (Real.toNNReal (σ^2)))}) L (𝓝 0) := by
  refine tendsto_of_terms_filter (inv_pos.mpr hσ) ?_ h₀ h₁ h₂ h₃ hε
  filter_upwards [hN] with n hn
  filter_upwards [h n,hδ n] with x hx hx'
  refine (hx.gap_corrected_posterior_gaussian_le hx' (hn) hσ (ψ n x)).trans (le_of_eq ?_)
  rw [inv_pow]
  ring

/-- A version of `bernstein_von_mises_gradient` along any filter, for a gradient field. -/
theorem tendsto_gradient_filter (hN : ∀ᶠ n in L, 0 < N n) {G : ∀ n, X n → ∀ x : M n, TangentSpace (I n) x → TangentSpace (I n) x → ℝ} (h : ∀ n, ∀ᵐ x ∂Q n, Setting (P₀ n) (V n x) (δ n x) (l n x) (Φ n x) (χ n x)) (hV : ∀ n, ∀ᵐ x ∂Q n, IsGradient (G n x) (Φ n x) (V n x)) (hσ : 0 < σ)
    (h₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < outside (P₀ n) (l n x) (χ n x)}) L (𝓝 0))
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < boundary (P₀ n) (V n x) (l n x) (χ n x)/√(N n : ℝ)}) L (𝓝 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < √(N n : ℝ)*supOn (χ n x) fun θ => Φ n x θ+(N n : ℝ)⁻¹*along (V n x) (l n x) θ-ψ n x+(N n : ℝ)⁻¹*δ n x θ}) L (𝓝 0))
    (h₃ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < supOn (χ n x) fun θ => σ^2-G n x θ (V n x θ) (V n x θ)}) L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < gap ((posterior (P₀ n) (l n x)).map fun θ => √(N n : ℝ)*(Φ n x θ-ψ n x)) (gaussianReal 0 (Real.toNNReal (σ^2)))}) L (𝓝 0) := by
  refine tendsto_of_terms_filter (inv_pos.mpr hσ) ?_ h₀ h₁ h₂ h₃ hε
  filter_upwards [hN] with n hn
  filter_upwards [h n,hV n] with x hx hx'
  refine (hx.gap_posterior_gaussian_le_of_isGradient hx' (hn) hσ (ψ n x)).trans (le_of_eq ?_)
  rw [inv_pow]
  ring

omit [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] [∀ n, TopologicalSpace (H n)] [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace (H n) (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, IsManifold (I n) 1 (M n)] [∀ n, OpensMeasurableSpace (M n)] in
/-- The three limits hold for the bounded Lipschitz distance, as in Definition 1 of the paper. -/
theorem tendsto_lipschitz_filter {ν : ∀ n, X n → Measure ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] (hν : ∀ n, ∀ᵐ x ∂Q n, IsFiniteMeasure (ν n x))
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {x | ε < gap (ν n x) κ}) L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q n {x | ε < lipschitzGap (ν n x) κ}) L (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [hν n] with x hx h₁
  exact lt_of_lt_of_le h₁ lipschitzGap_le

end Limits

end NonparametricBayes.SteinTheorem
end

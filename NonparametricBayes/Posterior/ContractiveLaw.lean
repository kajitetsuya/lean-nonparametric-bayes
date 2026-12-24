/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniqueness of invariant laws under contraction of bounded Lipschitz tests
An abstract tool for the distributional equation of GV (2017), Lemma 4.13,
pp. 72–73. No moment bound, compactness, or completeness is needed.
-/
@[expose] public section
open MeasureTheory Filter
open scoped Topology NNReal
namespace NonparametricBayes
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If a bounded Lipschitz test admits arbitrarily flat bounded replacements
with the same two integrals, those integrals agree. Centering the replacements
at one point avoids an integrability assumption on distance. -/
theorem integral_eq_of_flattening {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X → ℝ} {C : ℝ} {k : ℕ → ℝ≥0}
    (hk : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 0))
    (h : ∀ n, ∃ g : X → ℝ, (∀ x, ‖g x‖ ≤ C) ∧ LipschitzWith (k n) g ∧
      (∫ x, g x ∂μ) = (∫ x, f x ∂μ) ∧ (∫ x, g x ∂ν) = (∫ x, f x ∂ν)) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  choose g hb hg hμ hν using h
  have he (P : Measure X) [IsProbabilityMeasure P]
      (hp : ∀ n, (∫ x, g n x ∂P) = (∫ x, f x ∂P)) :
      Tendsto (fun n => g n x₀) atTop (𝓝 (∫ x, f x ∂P)) := by
    let F := fun n x => g n x₀ - g n x
    have hm (n) : Measurable (F n) := measurable_const.sub (hg n).continuous.measurable
    have ht (x : X) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_) (show Tendsto
        (fun n => (k n : ℝ) * dist x₀ x) atTop (𝓝 0) by simpa using hk.mul_const (dist x₀ x))
      exact (dist_eq_norm _ _).symm.le.trans ((hg n).dist_le_mul x₀ x)
    have hlim := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
      (f := fun _ => (0 : ℝ)) (fun _ => C+C) (fun n => (hm n).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun x =>
        (norm_sub_le _ _).trans (add_le_add (hb n x₀) (hb n x))) (.of_forall ht)
    have hi (n) : Integrable (g n) P :=
      Integrable.mono' (integrable_const C) (hg n).continuous.measurable.aestronglyMeasurable
        (.of_forall (hb n))
    have heq (n) : (∫ x, F n x ∂P) = g n x₀ - ∫ x, f x ∂P := by
      unfold F
      rw [integral_sub (integrable_const _) (hi n), hp]
      simp
    simp only [integral_zero, heq] at hlim
    simpa using hlim.add_const (∫ x, f x ∂P)
  exact tendsto_nhds_unique (he μ hμ) (he ν hν)

/-- A probability law is identified if every bounded Lipschitz function
can be replaced by a uniformly bounded test with a fixed strict contraction
of its Lipschitz constant while preserving both expectations. -/
theorem law_ext_contractive {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ≥0} (hr : r < 1)
    (h : ∀ (f : X → ℝ) (C : ℝ) (k : ℝ≥0), (∀ x, ‖f x‖ ≤ C) → LipschitzWith k f →
      ∃ g : X → ℝ, (∀ x, ‖g x‖ ≤ C) ∧ LipschitzWith (r*k) g ∧
        (∫ x, g x ∂μ) = (∫ x, f x ∂μ) ∧ (∫ x, g x ∂ν) = (∫ x, f x ∂ν)) :
    μ = ν := by
  let M : ProbabilityMeasure X := ⟨μ,inferInstance⟩
  let N : ProbabilityMeasure X := ⟨ν,inferInstance⟩
  suffices he : Tendsto (fun _ : ℕ => M) atTop (𝓝 N) from
    congrArg (fun p : ProbabilityMeasure X => (p : Measure X))
      (show M = N from tendsto_nhds_unique tendsto_const_nhds he)
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨B,hB⟩ ⟨k,hk⟩
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let C := B + ‖f x₀‖
  have hb (x) : ‖f x‖ ≤ C := by
    have he := dist_triangle (f x) (f x₀) 0
    rw [dist_zero_right, dist_zero_right] at he
    exact he.trans (add_le_add_left (hB x x₀) _)
  have hp : Tendsto (fun n : ℕ => ((r^n*k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (show (r : ℝ) < 1 by exact_mod_cast hr)).mul_const (k : ℝ)
  suffices eq : (∫ x, f x ∂μ) = ∫ x, f x ∂ν by
    change Tendsto (fun _ : ℕ => ∫ x, f x ∂μ) atTop (𝓝 (∫ x, f x ∂ν))
    rw [eq]
    exact tendsto_const_nhds
  apply integral_eq_of_flattening (C := C) (k := fun n => r^n*k) hp
  intro n
  induction n with
  | zero => exact ⟨f,hb,by simpa using hk,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨g,hg,hl,hμ,hν⟩ := ih
    obtain ⟨u,hu,hl',eμ,eν⟩ := h g C _ hg hl
    exact ⟨u,hu,by simpa only [pow_succ', mul_assoc] using hl', eμ.trans hμ, eν.trans hν⟩

end NonparametricBayes

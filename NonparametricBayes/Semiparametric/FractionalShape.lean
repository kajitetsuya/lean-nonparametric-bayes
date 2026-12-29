/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FractionalExperiment

/-! # A fractional limit for the actual sequence of experiments
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2 and (25), PDF pp. 7–8 and 19. This theorem uses the displayed center and power, with row-dependent statistical models and observation laws. The functional may itself depend on the row.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y X : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (Y n)} {ρ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (ρ n)]
    {w : ∀ n, Y n → X n → ℝ≥0∞} {S : ∀ n, Set (X n)} {ψ : ∀ n, X n → ℝ}
    {α : ℕ → ℝ} {b : H} {Z : ∀ n, Y n → H →ₗ[ℝ] ℝ} {θ : ℝ}

theorem fractional_bernstein_von_mises
    {g : ℝ → ∀ n, Y n → X n → ℝ≥0∞} {d : ℝ → (Σ n, Y n) → ℝ}
    (hw : ∀ n, Measurable (Function.uncurry (w n))) (hf : ∀ n, Measurable (ψ n))
    (hm : ∀ n, MeasurableSet (S n))
    (hn : ∀ᶠ z in outerLimit atTop P,
      (∫⁻ x, weight (w z.1 z.2) (α z.1) x ∂ρ z.1) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun z : Σ n, Y n =>
      posterior (ρ z.1) (w z.1 z.2) (α z.1) (ρ z.1) (S z.1)) (outerLimit atTop P) (𝓝 1))
    (hd : ∀ t, Tendsto (d t) (outerLimit atTop P) (𝓝 0))
    (he : ∀ t, ∀ᶠ z in outerLimit atTop P,
      expansion (ρ z.1) (S z.1) (w z.1 z.2) (g t z.1 z.2) (ψ z.1) θ
        (√(z.1:ℝ)) (√((z.1:ℝ)*α z.1)) (α z.1) (Z z.1 z.2) b t (d t z))
    (hr : ∀ t, Tendsto (fun z : Σ n, Y n => ratioMass (ρ z.1) (S z.1)
      (weight (g t z.1 z.2) (α z.1)) (weight (w z.1 z.2) (α z.1))) (outerLimit atTop P) (𝓝 1)) :
    shapeLimit (outerLimit atTop P)
      (fun z => scalarKernel (ρ z.1) (hw z.1) (α z.1) (hf z.1) z.2)
      (fun z => √(z.1:ℝ)) (fun z => √(α z.1))
      (fun z => θ+Z z.1 z.2 b/√(z.1:ℝ)) ⟨‖b‖^2,sq_nonneg _⟩ := by
  have ht := tendsto_fractional_bvm (I := Σ n, Y n) (X := fun z => X z.1)
    (ρ := fun z => ρ z.1) (F := fun z => ρ z.1) (w := fun z => w z.1 z.2)
    (a := fun z => α z.1) (Z := fun z => Z z.1 z.2) (ψ := fun z => ψ z.1) (θ := θ)
    (s := fun z => √(z.1:ℝ)) (u := fun z => √((z.1:ℝ)*α z.1)) (b := b)
    (S := fun z => S z.1) (g := fun t z => g t z.1 z.2)
    (fun z => (hw z.1).comp measurable_prodMk_left) (fun z => hf z.1) (fun z => hm z.1)
    hn hp hd he hr
  refine ht.congr fun z => ?_
  rw [scalar_law_eq,power_scale_eq (Nat.cast_nonneg _)]
  rfl

end NonparametricBayes.FractionalPosterior

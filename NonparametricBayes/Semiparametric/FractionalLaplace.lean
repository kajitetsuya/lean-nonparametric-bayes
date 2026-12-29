/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ShiftCondition
public import NonparametricBayes.Semiparametric.MatchedUpdate

/-! # Fractional posterior Gaussian approximation
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. With s = √n and u = √(nα), use the outer-probability filter of the experiments. The weak conclusion only needs the algebraic score identity in the specified direction.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter I} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ F : ∀ i, Measure (X i)} {w : ∀ i, X i → ℝ≥0∞}
    {S : ∀ i, Set (X i)} {ψ : ∀ i, X i → ℝ}
    {a s u : I → ℝ} {b : H} {Z : I → H →ₗ[ℝ] ℝ} {θ : ℝ}

/-- The fractional posterior with power `a`. The measure `F` is used when the normalizing constant
is zero or infinite. -/
def posterior {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) (w : Y → ℝ≥0∞) (a : ℝ) (F : Measure Y) :=
  weightedUpdate ρ (weight w a) F

theorem isProbabilityMeasure_posterior {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y)
    (w : Y → ℝ≥0∞) (a : ℝ)
    (F : Measure Y) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (posterior ρ w a F) := by unfold posterior;infer_instance

attribute [instance] isProbabilityMeasure_posterior

theorem exists_eventually_moment_eq {g : ∀ i, X i → ℝ≥0∞} {t : ℝ} {d : I → ℝ}
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (ψ i))
    (hm : ∀ i, MeasurableSet (S i))
    (hn : ∀ᶠ i in l, (∫⁻ x, weight (w i) (a i) x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => posterior (ρ i) (w i) (a i) (F i) (S i)) l (𝓝 1))
    (hd : Tendsto d l (𝓝 0))
    (he : ∀ᶠ i in l, expansion (ρ i) (S i) (w i) (g i)
      (ψ i) θ (s i) (u i) (a i) (Z i) b t (d i)) :
    ∃ e : I → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l,
      moment (posterior (ρ i) (w i) (a i) (F i)) (S i) t
        (fluctuation (ψ i) θ (s i) (u i) (Z i) b) /
          posterior (ρ i) (w i) (a i) (F i) (S i) =
        ENNReal.ofReal (exp (‖b‖^2*t^2/2+e i))*
          ratioMass (ρ i) (S i) (weight (g i) (a i)) (weight (w i) (a i)) :=
  exists_eventually_moment_eq_ofReal_exp (F := F) (g := fun i => weight (g i) (a i))
    (fun i => measurable_weight (hw i) (a i))
    (fun i => measurable_fluctuation (hf i) θ (s i) (u i) (Z i) b)
    hm hn hp hd (he.mono fun _ h => h.matching)

theorem tendsto_fractional_bvm [∀ i, IsProbabilityMeasure (F i)]
    {g : ℝ → ∀ i, X i → ℝ≥0∞} {d : ℝ → I → ℝ}
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (ψ i))
    (hm : ∀ i, MeasurableSet (S i))
    (hn : ∀ᶠ i in l, (∫⁻ x, weight (w i) (a i) x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => posterior (ρ i) (w i) (a i) (F i) (S i)) l (𝓝 1))
    (hd : ∀ t, Tendsto (d t) l (𝓝 0))
    (he : ∀ t, ∀ᶠ i in l, expansion (ρ i) (S i) (w i) (g t i)
      (ψ i) θ (s i) (u i) (a i) (Z i) b t (d t i))
    (hr : ∀ t, Tendsto (fun i => ratioMass (ρ i) (S i)
      (weight (g t i) (a i)) (weight (w i) (a i))) l (𝓝 1)) :
    Tendsto (fun i => law (posterior (ρ i) (w i) (a i) (F i))
      (measurable_fluctuation (hf i) θ (s i) (u i) (Z i) b))
      l (𝓝 (centered ⟨‖b‖^2,sq_nonneg _⟩)) :=
  tendsto_matched_update (F := F) (g := fun t i => weight (g t i) (a i))
    (fun i => measurable_weight (hw i) (a i))
    (fun i => measurable_fluctuation (hf i) θ (s i) (u i) (Z i) b)
    hm hn hp hd (fun t => (he t).mono fun _ h => h.matching.2) hr

end NonparametricBayes.FractionalPosterior

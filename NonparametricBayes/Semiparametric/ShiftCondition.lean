/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PoweredShift

/-! # A local condition on the two likelihood evaluations
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Assumption 2.1, PDF p. 7. Only the combined remainder is controlled, separately for each fixed t. The expansion may hold prior-almost everywhere on a retained set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped RealInnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace X]

def fluctuation (ψ : X → ℝ) (θ s u : ℝ) (Z : H →ₗ[ℝ] ℝ) (b : H) (x : X) :=
  u*(ψ x-(θ+Z b/s))

/-- The likelihood weight raised to the power `a`. -/
def weight (w : X → ℝ≥0∞) (a : ℝ) (x : X) := powerWeight (w x) a

theorem measurable_weight {w : X → ℝ≥0∞} (hw : Measurable w) (a : ℝ) :
    Measurable (weight w a) := (hw.ennreal_toReal.pow_const a).ennreal_ofReal

theorem measurable_fluctuation {ψ : X → ℝ} (hψ : Measurable ψ)
    (θ s u : ℝ) (Z : H →ₗ[ℝ] ℝ) (b : H) :
    Measurable (fluctuation ψ θ s u Z b) := by unfold fluctuation;fun_prop

/-- The likelihood and its shifted version have quadratic expansions on `S`, and the functional is
linear up to a remainder. The combined remainder is at most `d`. -/
def expansion (ρ : Measure X) (S : Set X) (w g : X → ℝ≥0∞)
    (ψ : X → ℝ) (θ s u a : ℝ) (Z : H →ₗ[ℝ] ℝ) (b : H) (t d : ℝ) :=
  0 < s ∧ 0 < u ∧ u^2 = a*s^2 ∧ 0 ≤ d ∧
  ∃ l₀ : ℝ, ∀ᵐ x ∂ρ.restrict S, ∃ (h : H) (e R R' : ℝ),
    ψ x-θ = ⟪b,h⟫+e ∧
    w x = ENNReal.ofReal (exp (l₀+logModel s Z h+R)) ∧
    g x = ENNReal.ofReal (exp (l₀+logModel s Z (offset t u b h)+R')) ∧
    |combined t u a e R R'| ≤ d

theorem expansion.matching {ρ : Measure X} {S : Set X} {w g : X → ℝ≥0∞}
    {ψ : X → ℝ} {θ s u a : ℝ} {Z : H →ₗ[ℝ] ℝ} {b : H} {t d : ℝ}
    (h : expansion ρ S w g ψ θ s u a Z b t d) :
    0 ≤ d ∧ matched ρ S (weight w a) (weight g a)
      (fluctuation ψ θ s u Z b) t (‖b‖^2*t^2/2) d := by
  obtain ⟨hs,hu,ha,hd,l₀,he⟩ := h
  refine ⟨hd,?_⟩
  filter_upwards [he] with x hx
  obtain ⟨y,e,R,R',hf,hw,hg,hb⟩ := hx
  exact ⟨_,hb,powerWeight_mul_expo_eq hs hu ha Z y b t e R R' l₀ hf hw hg⟩

end NonparametricBayes.FractionalPosterior

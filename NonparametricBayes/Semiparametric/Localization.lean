/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalEvents

/-! # Prior continuity and Gaussian localization without bounded information
GV (2017), Theorems 12.8–9, pp. 371–376. Exhaust compact intervals on the local scale. Bare pointwise membership does not provide this condition.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology
variable {J : Type*} {l : Filter J} {θ : ℝ} {s I : J → ℝ} {A : J → Set ℝ} {c U : ℝ}

/-- The sets `A j` are eventually contained in every neighborhood of `θ`. -/
def Shrinks (l : Filter J) (A : J → Set ℝ) (θ : ℝ) :=
  ∀ V ∈ 𝓝 θ, ∀ᶠ j in l, A j ⊆ V

/-- The sets `A j` eventually contain every bounded set on the local scale `s j`. -/
def Exhausts (l : Filter J) (A : J → Set ℝ) (θ : ℝ) (s : J → ℝ) :=
  ∀ R : ℝ, ∀ᶠ j in l, ∀ t : ℝ, |s j*(t-θ)| ≤ R → t ∈ A j

theorem Shrinks.flat (h : Shrinks l A θ) {p : ℝ → ℝ} (hp : ContinuousAt p θ)
    (h₀ : 0 < p θ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in l, Flat (fun x => ENNReal.ofReal (p x)) (ENNReal.ofReal (p θ)) (A j) δ :=
  h _ (continuous_flat hp h₀ hd)

theorem Shrinks.eventually_density_eq (h : Shrinks l A θ) {π₀ : Measure ℝ} {V : Set ℝ}
    (hv : V ∈ 𝓝 θ) {p : ℝ → ℝ≥0∞}
    (hp : π₀.restrict V = (volume.restrict V).withDensity p)
    (ha : ∀ j, MeasurableSet (A j)) :
    ∀ᶠ j in l, π₀.restrict (A j) = (volume.restrict (A j)).withDensity p := by
  filter_upwards [h V hv] with j hj
  have he := congrArg (fun μ : Measure ℝ => μ.restrict (A j)) hp
  simpa only [restrict_withDensity (ha j),Measure.restrict_restrict_of_subset hj] using he

theorem Exhausts.eventually_measureReal_target_le (h : Exhausts l A θ s) (hc : 0 < c)
    (hI : ∀ᶠ j in l, c ≤ I j)
    (hs : ∀ᶠ j in l, 0 < s j) (U : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ j in l, ∀ G : ℝ, |G| ≤ U → (target θ (s j) (I j) G).real (A j)ᶜ ≤ t := by
  have hl : Tendsto (fun r : ℝ => momentBudget c U / exp (c/8*r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < c/8)))
  obtain ⟨r,hr⟩ := (hl.eventually (ge_mem_nhds ht)).exists
  filter_upwards [h (√r),hI,hs] with j hj hi hp
  intro G hg
  refine (measureReal_target_le_momentBudget hc hi hg hp θ ?_).trans hr
  intro x hx
  have he := lt_of_not_ge fun h' => hx (hj x h')
  unfold weight
  nlinarith [(sqrt_lt' (by linarith [sqrt_nonneg r] : 0 < |s j*(x-θ)|)).mp he,
    sq_abs (s j*(x-θ))]

theorem split_errors_le {t w a b : ℝ} (ht : 0 < t) (hw : 1 ≤ w)
    (ha : a ≤ t/3*w) (hb : b ≤ t/3*w) : a+b+t/3 ≤ t*w := by nlinarith

end NonparametricBayes.LocalAsymptoticNormality

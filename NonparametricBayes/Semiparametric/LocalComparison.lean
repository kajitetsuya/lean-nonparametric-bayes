/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalMoment
public import NonparametricBayes.GaussianProcess.RandomNormal

/-! # Local normal comparison with explicit information and score budgets
GV (2017), Theorems 12.8–9, pp. 371–376. This argument applies before imposing an asymptotic regime.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {S W : Measure ℝ} [IsProbabilityMeasure S] [IsFiniteMeasure W]
    {θ s I G c L a d e κ r : ℝ} {A : Set ℝ}

def cost (c L a d e κ : ℝ) :=
  2*d+4*(κ+e+(2*a/(c/8))*momentBudget c L)

theorem tvDist_target_le_cost
    (hc : 0 < c) (hI : c ≤ I) (hG : |G| ≤ L) (hs : 0 < s)
    (ha : 0 ≤ a) (ha' : 2*a ≤ c/8) (hd : 0 ≤ d) (hk : 0 ≤ κ)
    (hl : (target θ s I G).real Aᶜ ≤ e) (hw : Captures S W r d)
    (h : LocalBounds (target θ s I G) W A (weight θ s) a κ) :
    tvDist S (target θ s I G) ≤ cost c L a d e κ := by
  obtain ⟨hi,hu⟩ := target_moment hc hI hG hs θ
  refine (h.tvDist_le hw (by unfold weight;fun_prop) (weight_nonneg _ _) hi ha
    (by positivity) ha' hd hk).trans ?_
  unfold cost
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*a/(c/8))]

/-- All budgets may be shared across an entire family of experiments
or data. The retained marginal W may depend on the observed data. -/
def Certified (S : Measure ℝ) (θ s I G c L a d e κ : ℝ) :=
  0 < s ∧ c ≤ I ∧ |G| ≤ L ∧
    ∃ (A : Set ℝ) (W : Measure ℝ) (_ : IsFiniteMeasure W) (r : ℝ),
      (target θ s I G).real Aᶜ ≤ e ∧ Captures S W r d ∧
      LocalBounds (target θ s I G) W A (weight θ s) a κ

theorem Certified.tvDist_target_le_cost (h : Certified S θ s I G c L a d e κ)
    (hc : 0 < c) (ha : 0 ≤ a) (ha' : 2*a ≤ c/8) (hd : 0 ≤ d) (hk : 0 ≤ κ) :
    tvDist S (target θ s I G) ≤ cost c L a d e κ := by
  obtain ⟨hs,hI,hG,_,_,_,_,hl,hw,h⟩ := h
  exact LocalAsymptoticNormality.tvDist_target_le_cost hc hI hG hs ha ha' hd hk hl hw h

variable {X : Type*} [MeasurableSpace X]

/-- The normal limit law of the posterior, centered at the efficient location given by the score
`Z`. -/
def comparison (θ s I : ℝ) {Z : X → ℝ} (hz : Measurable Z) :=
  normalKernel (f := fun x => location θ s I (Z x)) (by unfold location;fun_prop)
    (measurable_const (a := var s I))

theorem isMarkovKernel_comparison (θ s I : ℝ) {Z : X → ℝ} (hz : Measurable Z) :
    IsMarkovKernel (comparison θ s I hz) := by unfold comparison;infer_instance

attribute [instance] isMarkovKernel_comparison

theorem comparison_apply (θ s I : ℝ) {Z : X → ℝ} (hz : Measurable Z) (x : X) :
    comparison θ s I hz x = target θ s I (Z x) := rfl

end NonparametricBayes.LocalAsymptoticNormality

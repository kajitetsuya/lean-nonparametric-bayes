/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ExponentialSlack

/-! # A finite-sample total variation comparison for local marginal experiments
GV (2017), Theorems 12.8–9, pp. 371–376. Separate localization of the target, posterior mass leakage, and the cost of nuisance transport.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

variable {X : Type*} [MeasurableSpace X] {P S W : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure S] [IsFiniteMeasure W]
    {A : Set X} {w : X → ℝ} {a b c d κ : ℝ}

/-- Relative bounds on the retained marginal with one fixed scale.
Only the lower comparison needs the reference mass lost outside A. -/
def LocalBounds (P W : Measure X) (A : Set X) (w : X → ℝ) (a κ : ℝ) :=
  ∀ B, MeasurableSet B →
    (1-κ)*(∫ x in B ∩ A, exp (-(a*w x)) ∂P) ≤ W.real B ∧
    W.real B ≤ ∫ x in B, exp (a*w x) ∂P

theorem le_slack (hm : Measurable w) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => exp (b*w x)) P)
    (B : Set X) (ha : 0 ≤ a) (hb : 0 < b) (hk : 0 ≤ κ) :
    P.real B ≤ (1-κ)*(∫ x in B, exp (-(a*w x)) ∂P) + κ +
      (2*a/b)*(∫ x, exp (b*w x) ∂P) := by
  have h₁ : Integrable (fun x => exp (-(a*w x))) P := by
    simpa only [neg_mul] using integrable_exp_small hm hw hi (show -a ≤ b by linarith)
  let f := fun x => (1-κ)*exp (-(a*w x))
  let g := fun x => (2*a/b)*exp (b*w x)
  have hf : Integrable f (P.restrict B) := (h₁.const_mul _).integrableOn
  have hg : Integrable g (P.restrict B) := (hi.const_mul _).integrableOn
  have ht : (∫ _ in B, (1:ℝ) ∂P) ≤ ∫ x in B, f x + κ + g x ∂P :=
    integral_mono (integrable_const _) ((hf.add (integrable_const _)).add hg)
      (fun x => le_distortion ha hb (hw _) hk)
  rw [setIntegral_const,smul_eq_mul,mul_one,
    integral_add (show Integrable (fun x => f x+κ) (P.restrict B) from hf.add (integrable_const κ)) hg,
    integral_add hf (integrable_const κ),setIntegral_const,smul_eq_mul] at ht
  unfold f g at ht
  rw [integral_const_mul,integral_const_mul] at ht
  exact ht.trans (add_le_add
    (add_le_add le_rfl (mul_le_of_le_one_left hk measureReal_le_one))
    (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)) (by positivity)))

theorem LocalBounds.tvDist_le (h : LocalBounds P W A w a κ) (hs : Captures S W c d)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable (fun x => exp (b*w x)) P)
    (ha : 0 ≤ a) (hb : 0 < b) (hh : 2*a ≤ b) (hd : 0 ≤ d) (hk : 0 ≤ κ) :
    tvDist S P ≤ 2*d+4*(κ+P.real Aᶜ+(2*a/b)*(∫ x, exp (b*w x) ∂P)) := by
  have ht := event_slack_le hw hi univ ha hb hh
  rw [probReal_univ] at ht
  have he : 0 ≤ (∫ x, exp (b*w x) ∂P) := integral_nonneg fun _ => (exp_pos _).le
  refine hs.comparison_le hd (by positivity) ?_ ?_
  · linarith [(h univ MeasurableSet.univ).2,show 0 ≤ P.real Aᶜ from measureReal_nonneg]
  intro B hB
  have hv : P.real B ≤ P.real (B ∩ A) + P.real Aᶜ :=
    (measureReal_mono (show B ⊆ B ∩ A ∪ Aᶜ by grind)).trans (measureReal_union_le _ _)
  linarith [le_slack hm hw hi (B ∩ A) ha hb hk,(h B hB).1]

end NonparametricBayes.LocalAsymptoticNormality

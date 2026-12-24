/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SwitchPosterior

/-! # Tests against the full transported envelopes
Rousseau and Szabó, arXiv:1504.04814v3, (2.7), (2.9), and
(C2), PDF pp. 7 and 10. The envelope supremum includes every
label. Each test covers the entire relative ball, including
parameters that have zero prior mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Classical
namespace NonparametricBayes.SwitchGrid

attribute [local instance] discreteOption optionPoints tokenLaw_probability

variable {k : ℕ} {r : ℝ}

def rejection (j : Fin k) : Set (Token k) := {none,some j}

def envelope (r : ℝ) (l : Fin k) (x : Space) : Measure (Token k) :=
  Measure.count.withDensity (fun y => ⨆ b : Fin k, like r y (transport r l b x))

theorem envelope_support (hr : 0 < r) (l : Fin k) {p : Bool × Fin k}
    {x : Space} (hx : x ∈ patch r p) {y : Token k} (hy : y ∉ rejection p.2) :
    (⨆ b : Fin k, like r y (transport r l b x)) = 0 := by
  have hy₀ : y ≠ none := fun hh => hy (Or.inl hh)
  have hy₁ : y ≠ some p.2 := fun hh => hy (Or.inr hh)
  have hz (d : Bool) : tokenResponse k (some (d,p.2)) {y} = 0 := by
    simp [tokenResponse,atomMix,hy₀.symm,hy₁.symm]
  refine le_bot_iff.mp (iSup_le fun b => ?_)
  rw [like,transport]
  split
  · rw [law,decode_patch hr hx]
    exact (hz p.1).le
  rw [decode_patch hr hx]
  change law k r (emit r b (some p.2)) {y} ≤ _
  rw [emit,law_center hr]
  exact (hz (decide (b = p.2))).le

theorem envelope_miss (hr : 0 < r) (l : Fin k) {p : Bool × Fin k}
    {x : Space} (hx : x ∈ patch r p) :
    (∫⁻ y, 1-(rejection p.2).indicator 1 y ∂envelope r l x) = 0 := by
  have he (y : Token k) : 1 - (rejection p.2).indicator (1 : Token k → ℝ≥0∞) y =
      (rejection p.2)ᶜ.indicator 1 y := by
    by_cases h : y ∈ rejection p.2 <;> simp [h]
  have hm := (Set.to_countable (rejection p.2)).measurableSet
  simp_rw [he]
  rw [lintegral_indicator_one hm.compl,envelope,withDensity_apply _ hm.compl]
  refine le_bot_iff.mp (le_trans (setLIntegral_mono' hm.compl (g := fun _ => 0) ?_) (by simp))
  exact fun y hy => (envelope_support hr l hx hy).le

theorem rejection_mass (j : Fin k) : tokenLaw k (rejection j) ≤ (k:ℝ≥0∞)⁻¹ := by
  refine (measure_union_le (μ := tokenLaw k) {none} {some j}).trans ?_
  rw [token_null,token_weight,zero_add]

theorem switch_tests [NeZero k] (hr : 0 < r) (hu : 3*r < 1) (l : Fin k)
    {c : ℝ} (hc : 0 ≤ c) (hk : (k:ℝ≥0∞)⁻¹ ≤ layerDecay c) :
    ∀ θ ∈ supportSet r l, Testable (tokenLaw k) (envelope r l)
      {x | dist θ x ≤ 1/8*‖θ‖} (layerDecay (c*‖θ‖^2)) (layerDecay (c*‖θ‖^2)) := by
  rintro _ ⟨j,rfl⟩
  cases j with
  | none =>
    refine ⟨1,measurable_const,fun _ => le_rfl,?_,fun _ _ => by simp⟩
    simp [emit,layerDecay]
  | some j =>
    let A := rejection j
    have hm := (Set.to_countable A).measurableSet
    refine ⟨A.indicator 1,measurable_const.indicator hm,
      fun x => by by_cases h : x ∈ A <;> simp [h],?_,?_⟩
    · rw [lintegral_indicator_one hm]
      have he : ‖emit r l (some j)‖ ≤ 1 := by
        by_cases h : l = j
        · subst j; exact (emit_self hr l).le
        rw [emit_other hr h];linarith
      exact ((rejection_mass j).trans hk).trans (transport_decay_mono
        (mul_le_of_le_one_right hc (pow_le_one₀ (norm_nonneg _) he)))
    intro x hx
    have hd : dist (emit r l (some j)) x ≤ 1/8*‖emit r l (some j)‖ := hx
    have hv : x ∈ patch r (direction l j) := by
      rw [patch,mem_closedBall,dist_comm]
      exact hd.trans (by
        change 1/8*‖emit r l (some j)‖ ≤ ‖emit r l (some j)‖/4
        linarith [norm_nonneg (emit r l (some j))])
    exact (envelope_miss hr l hv).le.trans bot_le

theorem switch_bands [NeZero k] (hr : 0 < r) (hu : 3*r < 1) (l : Fin k)
    {c : ℝ} (hc : 0 ≤ c) (hk : (k:ℝ≥0∞)⁻¹ ≤ layerDecay c) :
    TransportBands (tokenLaw k) (envelope r l) (supportSet r l) norm dist (1/8) c (3*r) := by
  refine ⟨switch_tests hr hu l hc hk,?_⟩
  intro u hu'
  let F := ({emit r l (some l)} : Finset Space).filter fun x =>
    u ≤ ‖x‖ ∧ ‖x‖ ≤ 2*u
  refine ⟨F,?_,?_,?_⟩
  · have hF : F.card ≤ 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
    exact (show (F.card:ℝ) ≤ 1 by exact_mod_cast hF).trans (one_le_exp (by positivity))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_singleton] at h₁
    exact ⟨⟨some l,h₁.symm⟩,h₂⟩
  intro x hx h₁ h₂
  have he := outer_unique hr hx (hu'.trans h₁)
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr he,h₁,h₂⟩,?_⟩
  have hp : 0 < u := by linarith
  rw [dist_self]
  positivity

end NonparametricBayes.SwitchGrid

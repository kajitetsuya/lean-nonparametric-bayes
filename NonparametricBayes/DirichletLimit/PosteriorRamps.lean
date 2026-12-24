/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.CdfTails

/-! # From conditional process brackets to the actual cdf tail law
GV (2017), Corollary 12.4, p. 365. The comparison uses tests on the product
realization. Its conclusion concerns the given Dirichlet law on
random probability measures.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open SignWalk
attribute [local instance] exponential_probability

variable {I : Type*} {Q : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure Q]
    {α : Measure ℝ} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure D]
    {c : ℝ → I} {f : I → ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}

theorem realization_event (hc : ∀ t, f (c t) = (Iic t).indicator 1)
    (Q : Measure (ProbabilityMeasure ℝ)) [IsProbabilityMeasure Q]
    (x : Fin n → ℝ) (i : Fin n) (two : Bool) (a : ℝ) :
    exceedSet c two (posterior x i f Q true) a =
      lifted (weighted x i) ⁻¹' cdfEvent Q n two a := by
  ext z
  simp only [exceedSet,mem_ofPred_eq,cross,posterior,cdf_coordinate hc,
    mem_preimage,cdfEvent]

theorem cdf_brackets (h : IsDirichletProcess α D)
    (hc : ∀ t, f (c t) = (Iic t).indicator 1) (i : Fin n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    {target : ((I → ℝ) → ℝ) → ℝ} {r : ℝ} (hh : Brackets α D x f Q target r)
    (two : Bool) (a : ℝ) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) :
    d*cdfTail Q n two (a+d) ≤ target (rampTest c two a d)+r ∧
      target (rampTest c two a d)-r ≤ d*cdfTail Q n two a := by
  let M := posteriorSpace D (α.real univ) n
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have : IsProbabilityMeasure M := augment_probability ha (Nat.zero_lt_of_lt i.isLt)
  have he := realizes h i hq
  have hm (u) : MeasurableSet (exceedSet c two (posterior x i f Q true) u) := by
    rw [realization_event hc]
    exact he.measurable (cdfEvent_measurable _ _ _ _)
  have hv (u) : M.real (exceedSet c two (posterior x i f Q true) u) = cdfTail Q n two u := by
    rw [realization_event hc,measureReal_def,he.measure_preimage
      (cdfEvent_measurable _ _ _ _).nullMeasurableSet]
    rfl
  have ht := ramp_sandwich (P := M) hd.1 (hm a) (hm (a+d))
    (hh i _ (ramp_lipschitz c two a hd) true)
  rwa [hv,hv] at ht

theorem posterior_ramps (h : IsDirichletProcess α D)
    (hc : ∀ t, f (c t) = (Iic t).indicator 1) {x : ∀ n, Fin n → ℝ}
    {R : ℕ → Measure (ProbabilityMeasure ℝ)} [∀ n, IsProbabilityMeasure (R n)]
    (hq : ∀ n, IsDirichletProcess (α + ∑ j, Measure.dirac (x n j)) (R n))
    {target : ((I → ℝ) → ℝ) → ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Brackets α D (x n) f (R n) target ε)
    (two : Bool) :
    RampLimits (fun n => cdfTail (R n) n two) (fun a d => target (rampTest c two a d)) := by
  intro a _ d hd ε hε
  filter_upwards [hb ε hε,eventually_gt_atTop 0] with n hn h₀
  exact cdf_brackets h hc ⟨0,h₀⟩ (hq n) hn two a hd

end NonparametricBayes.BridgeLimit

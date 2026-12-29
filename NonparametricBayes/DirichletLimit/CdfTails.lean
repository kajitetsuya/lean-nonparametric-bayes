/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RampSandwich
public import NonparametricBayes.DirichletLimit.ConditionalTransfer
public import Mathlib.Probability.CDF

/-! # Measurability of posterior cdf tail events
GV (2017), Corollary 12.4, p. 365. The supremum over real thresholds reduces to
rational thresholds by right continuity. The cdf of the posterior
mean is the predictive cdf.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open SignWalk
open scoped Topology

def cdfEvent (Q : Measure (ProbabilityMeasure ℝ)) (n : ℕ) (two : Bool) (a : ℝ) :=
  {p : ProbabilityMeasure ℝ | ∃ t : ℝ, a < statistic two
    (√(n:ℝ)*(cdf (p : Measure ℝ) t - cdf (sampleOnce ℝ ∘ₘ Q) t))}

/-- The `Q`-probability that the scaled cdf fluctuation around the posterior mean exceeds `a` at
some threshold, in absolute value if `two` is true. -/
def cdfTail (Q : Measure (ProbabilityMeasure ℝ)) (n : ℕ) (two : Bool) (a : ℝ) :=
  Q.real (cdfEvent Q n two a)

variable {I : Type*} {Q : Measure (ProbabilityMeasure ℝ)} [IsProbabilityMeasure Q]
    {c : ℝ → I} {f : I → ℝ → ℝ} {n : ℕ}

theorem statistic_continuous (two : Bool) : Continuous (statistic two) := by
  cases two <;> unfold statistic <;> simp <;> fun_prop

theorem measurableSet_cdfEvent (Q : Measure (ProbabilityMeasure ℝ)) [IsProbabilityMeasure Q]
    (n : ℕ) (two : Bool) (a : ℝ) : MeasurableSet (cdfEvent Q n two a) := by
  let S := sampleOnce ℝ ∘ₘ Q
  let F := fun (p : ProbabilityMeasure ℝ) t =>
    statistic two (√(n:ℝ)*(cdf (p : Measure ℝ) t - cdf S t))
  have he : cdfEvent Q n two a = ⋃ q : ℚ, {p | a < F p q} := by
    ext p
    refine ⟨?_,fun hp => ?_⟩
    · rintro ⟨t,h⟩
      obtain ⟨u,_,hu,ht⟩ := Real.exists_seq_rat_strictAnti_tendsto t
      have hw : Tendsto (fun j => (u j:ℝ)) atTop (𝓝[≥] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun j => (hu j).le⟩
      have hh : ContinuousWithinAt (F p) (Ici t) t :=
        (statistic_continuous two).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.mul (((cdf (p : Measure ℝ)).right_continuous t).sub
            ((cdf S).right_continuous t)))
      obtain ⟨j,hj⟩ := ((hh.tendsto.comp hw).eventually (lt_mem_nhds h)).exists
      exact mem_iUnion.mpr ⟨u j,hj⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact ⟨q,hq⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  have hc : Measurable (fun p : ProbabilityMeasure ℝ => cdf (p : Measure ℝ) q) := by
    simp_rw [cdf_eq_real]
    exact ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtypeVal).ennreal_toReal
  exact measurableSet_lt measurable_const ((statistic_continuous two).measurable.comp
    (measurable_const.mul (hc.sub measurable_const)))

theorem fluctuation_eq_sqrt (hc : ∀ t, f (c t) = (Iic t).indicator 1)
    (x : Fin n → ℝ) (p : ProbabilityMeasure ℝ) (t : ℝ) :
    fluctuation n f (shifted Q x f true) p (c t) =
      √(n:ℝ)*(cdf (p : Measure ℝ) t-cdf (sampleOnce ℝ ∘ₘ Q) t) := by
  have he : Integrable (f (c t)) (sampleOnce ℝ ∘ₘ Q) := by
    rw [hc]
    exact (integrable_const _).indicator measurableSet_Iic
  unfold fluctuation
  rw [shifted,ite_eq_left rfl,center,atMeasure]
  unfold atMeasure
  rw [predictive_integral Q he,hc,cdf_eq_real,cdf_eq_real,
    integral_indicator measurableSet_Iic,integral_indicator measurableSet_Iic,
    ]
  simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]

end NonparametricBayes.BridgeLimit

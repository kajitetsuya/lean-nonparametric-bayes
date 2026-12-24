/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Recovering moments of independent summands

These lemmas permit an extended-value version of GV (2017), Lemma B.8(vi),
p. 523. The argument uses pairwise independence rather than a product representation.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace NonparametricBayes

variable {ι Ω : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}

/-- If an integrable pairwise independent family has an Lᵖ sum, each member is
in Lᵖ. Conditional expectation onto one member recovers it up to a constant. -/
theorem memLp_of_independent_sum {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (hind : Pairwise fun i j => IndepFun (f i) (f j) μ)
    (hs : MemLp (∑ i, f i) p μ) (i : ι) : MemLp (f i) p μ := by
  classical
  let m := (inferInstance : MeasurableSpace ℝ).comap (f i)
  have hle : m ≤ mΩ := (hm i).comap_le
  have hfi : StronglyMeasurable[m] (f i) :=
    (show Measurable[m] (f i) from Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hrest : ∀ᵐ x ∂μ, ∀ j, j ≠ i → μ[f j | m] x = ∫ y, f j y ∂μ := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hji : j = i
    · exact .of_forall fun _ h => (h hji).elim
    have hj : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap (f j)] (f j) :=
      (show Measurable[(inferInstance : MeasurableSpace ℝ).comap (f j)] (f j) from
        Measurable.of_comap_le le_rfl).stronglyMeasurable
    filter_upwards [condExp_indep_eq (hm j).comap_le hle hj (hind hji)] with x hx
    exact fun _ => hx
  let c := ∑ j ∈ Finset.univ.erase i, ∫ y, f j y ∂μ
  have hcond : MemLp (μ[∑ j, f j | m]) p μ := hs.condExp hp
  refine (hcond.sub (memLp_const c)).ae_eq ?_
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun j _ => hi j) m, hrest]
    with x hx hr
  rw [Pi.sub_apply, hx, Finset.sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    condExp_of_stronglyMeasurable hle hfi (hi i)]
  have hc : (∑ j ∈ Finset.univ.erase i, μ[f j | m] x) = c :=
    Finset.sum_congr rfl fun j hj => hr j (Finset.mem_erase.mp hj).1
  rw [hc, add_sub_cancel_right]

/-- Pairwise independent variances add in extended values under first moments
alone. In particular, no cancellation can hide an infinite variance. -/
theorem evariance_independent_sum (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ) (hind : Pairwise fun i j => IndepFun (f i) (f j) μ) :
    evariance (∑ i, f i) μ = ∑ i, evariance (f i) μ := by
  by_cases h : ∀ i, MemLp (f i) 2 μ
  · have hs : MemLp (∑ i, f i) 2 μ := by
      simpa only [← Finset.sum_apply] using
        (memLp_finsetSum Finset.univ (fun i _ => h i))
    apply (ENNReal.toReal_eq_toReal_iff' hs.evariance_ne_top
      (ENNReal.sum_ne_top.mpr (fun i _ => (h i).evariance_ne_top))).mp
    rw [ENNReal.toReal_sum (fun i _ => (h i).evariance_ne_top)]
    exact IndepFun.variance_sum (fun i _ => h i) (fun _ _ _ _ hij => hind hij)
  · push Not at h
    obtain ⟨i, hi'⟩ := h
    have hn : ¬MemLp (∑ j, f j) 2 μ :=
      fun hs => hi' (memLp_of_independent_sum (by norm_num) hm hi hind hs i)
    rw [evariance_eq_top ((integrable_finsetSum' _ (fun j _ => hi j)).1) hn]
    apply le_antisymm _ le_top
    exact (evariance_eq_top (hm i).aestronglyMeasurable hi').ge.trans
      (Finset.single_le_sum (f := fun j => evariance (f j) μ) (fun _ _ => bot_le)
        (Finset.mem_univ i))

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.DensityHull
public import NonparametricBayes.Testing.MajorantRisk

/-! # Sharp uniform testing thresholds
GV (2017), Proposition D.1, pp. 533–534. Attainment follows directly
from a separator. No least favorable alternative is presumed.
-/
@[expose] public section
open MeasureTheory Set Filter
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} {S : Set (X → ℝ)} {a b u : ℝ}

/-- Exact threshold equivalence. A bounded null density is enough and
will be arranged by adding the null law to a finite reference. -/
theorem densityRisk_threshold_iff (hp : Integrable p μ)
    (hp' : ∀ᵐ x ∂μ, p x ≤ 1) (hi : ∀ q ∈ S, Integrable q μ)
    (hn : ∀ q ∈ S, ∀ᵐ x ∂μ, 0 ≤ q x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ φ : X → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧
       ∀ q ∈ S, densityRisk μ p q φ a b ≤ u) ↔
    ∀ q ∈ convexHull ℝ S, densityOverlap μ p q a b ≤ u := by
  constructor
  · rintro ⟨φ,hm,hu,ht⟩ q hq
    exact (densityOverlap_le_risk hm hu hp (integrable_hull hi hq) a b).trans
      (densityRisk_le hi hm hu ht hq)
  intro h
  let D := fun (q : X → ℝ) x => a*p x - b*q x
  let F := D '' convexHull ℝ S
  let δ := a * (∫ x, p x ∂μ) - u
  have hc : Convex ℝ F := difference_convex p a b (convex_convexHull _ _)
  have hI : ∀ f ∈ F, Integrable f μ := by
    rintro _ ⟨q,hq,rfl⟩
    exact (hp.const_mul a).sub ((integrable_hull hi hq).const_mul b)
  have hB : ∀ f ∈ F, ∃ B : ℝ, ∀ᵐ x ∂μ, f x ≤ B := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨a,?_⟩
    filter_upwards [hp',nonneg_hull hn hq] with x hx hy
    exact (sub_le_self _ (mul_nonneg hb hy)).trans (mul_le_of_le_one_right ha hx)
  have hD : ∀ f ∈ F, δ ≤ ∫ x, max (f x) 0 ∂μ := by
    rintro _ ⟨q,hq,rfl⟩
    have hh := h q hq
    rw [densityOverlap_deficit_eq hp (integrable_hull hi hq)] at hh
    unfold δ D
    linarith
  obtain ⟨g,hg,hu,hw⟩ := exists_majorant_risk_test hc hI hB hD
  refine ⟨fun x => 1-g x,measurable_const.sub hg,test_complement_mem_Icc hu,?_⟩
  intro q hq
  have hh := hw (D q) ⟨q,subset_convexHull ℝ S hq,rfl⟩
  rw [densityRisk_accept_eq hg hu hp (hi q hq)]
  unfold δ D at hh
  linarith

/-- For nonempty alternatives the optimal upper bound is attained.
The supremum of simple-pair minima can fail to be a maximum. -/
theorem isLeast_setOf_exists_and_measurable (hp : Integrable p μ)
    (hp' : ∀ᵐ x ∂μ, p x ≤ 1) (hi : ∀ q ∈ S, Integrable q μ)
    (hn : ∀ q ∈ S, ∀ᵐ x ∂μ, 0 ≤ q x) (hs : S.Nonempty) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast {u : ℝ | ∃ φ : X → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧
      ∀ q ∈ S, densityRisk μ p q φ a b ≤ u}
      (sSup ((fun q => densityOverlap μ p q a b) '' convexHull ℝ S)) := by
  have he := hs.mono (subset_convexHull ℝ S)
  have hu : BddAbove ((fun q => densityOverlap μ p q a b) '' convexHull ℝ S) := by
    refine ⟨a * ∫ x, p x ∂μ,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    dsimp only
    rw [densityOverlap_deficit_eq hp (integrable_hull hi hq)]
    exact sub_le_self _ (integral_nonneg fun _ => le_max_right _ _)
  constructor
  · exact (densityRisk_threshold_iff hp hp' hi hn ha hb).mpr fun q hq => le_csSup hu ⟨q,hq,rfl⟩
  intro u ht
  refine csSup_le (he.image _) ?_
  rintro _ ⟨q,hq,rfl⟩
  exact (densityRisk_threshold_iff hp hp' hi hn ha hb).mp ht q hq

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.DensityRisk

/-! # Passing to the convex hull of a family of alternatives
GV (2017), Proposition D.1, pp. 533–534. The total masses of the
alternatives can differ and need not be uniformly bounded.
-/
@[expose] public section
open MeasureTheory Set Filter
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q φ : X → ℝ}
    {S : Set (X → ℝ)} {a b u : ℝ}

theorem integrable_hull (hi : ∀ q ∈ S, Integrable q μ)
    (hq : q ∈ convexHull ℝ S) : Integrable q μ := by
  suffices convexHull ℝ S ⊆ {f | Integrable f μ} from this hq
  apply convexHull_min (fun f hf => hi f hf)
  intro f hf g hg c d _ _ _
  change Integrable f μ at hf
  change Integrable g μ at hg
  exact (hf.smul c).add (hg.smul d)

theorem nonneg_hull (hn : ∀ q ∈ S, ∀ᵐ x ∂μ, 0 ≤ q x)
    (hq : q ∈ convexHull ℝ S) : ∀ᵐ x ∂μ, 0 ≤ q x := by
  suffices convexHull ℝ S ⊆ {f | ∀ᵐ x ∂μ, 0 ≤ f x} from this hq
  apply convexHull_min (fun f hf => hn f hf)
  intro f hf g hg c d hc hd _
  change ∀ᵐ x ∂μ, 0 ≤ f x at hf
  change ∀ᵐ x ∂μ, 0 ≤ g x at hg
  change ∀ᵐ x ∂μ, 0 ≤ c*f x + d*g x
  filter_upwards [hf,hg] with x hx hy
  exact add_nonneg (mul_nonneg hc hx) (mul_nonneg hd hy)

theorem densityRisk_le (hi : ∀ q ∈ S, Integrable q μ)
    (hm : Measurable φ) (hu : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (h : ∀ q ∈ S, densityRisk μ p q φ a b ≤ u)
    (hq : q ∈ convexHull ℝ S) : densityRisk μ p q φ a b ≤ u := by
  let T := {f | Integrable f μ ∧ densityRisk μ p f φ a b ≤ u}
  suffices convexHull ℝ S ⊆ T from (this hq).2
  apply convexHull_min (fun f hf => And.intro (hi f hf) (h f hf))
  rintro f ⟨hf,hf'⟩ g ⟨hg,hg'⟩ c d hc hd he
  refine ⟨(hf.smul c).add (hg.smul d),?_⟩
  have h1 :=
      integrable_test_mul (φ := fun x => 1-φ x) (measurable_const.sub hm)
        (test_complement_mem_Icc hu) hf
  have h2 :=
      integrable_test_mul (φ := fun x => 1-φ x) (measurable_const.sub hm)
        (test_complement_mem_Icc hu) hg
  have hid : densityRisk μ p (c • f + d • g) φ a b =
      c*densityRisk μ p f φ a b + d*densityRisk μ p g φ a b := by
    have hh : (fun x => (1-φ x) * (c • f + d • g) x) =
        fun x => c*((1-φ x)*f x) + d*((1-φ x)*g x) := by
      funext x
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    unfold densityRisk
    rw [hh,integral_add (h1.const_mul c) (h2.const_mul d),integral_const_mul,integral_const_mul]
    linarith [congrArg (fun z => z * (a * ∫ x, φ x * p x ∂μ)) he]
  rw [hid]
  linarith [mul_le_mul_of_nonneg_left hf' hc,mul_le_mul_of_nonneg_left hg' hd,
    congrArg (fun z => z*u) he]

omit [MeasurableSpace X] in
/-- Weighted signed differences in the order null minus alternative. -/
theorem difference_convex (p : X → ℝ) (a b : ℝ) (hs : Convex ℝ S) :
    Convex ℝ ((fun q x => a*p x - b*q x) '' S) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ c d hc hd he
  refine ⟨_,hs hf hg hc hd he,?_⟩
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [congrArg (fun z => z * (a*p x)) he]

end NonparametricBayes

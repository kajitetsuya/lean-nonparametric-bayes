/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PosteriorCenter

/-! # Approximation by integrable upper and lower test statistics
GV (2017), Theorem 12.2, pp. 364–365. On the realization space the target
statistic need not be measurable. An integrable pointwise bound on
the perturbation controls both outer and inner test expectations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω → ℝ} {r b : ℝ}

/-- The function `f`, not necessarily measurable, lies between two integrable functions whose
means are within `r` of `b`. -/
def Sandwich (P : Measure Ω) (f : Ω → ℝ) (b r : ℝ) :=
  ∃ l u : Ω → ℝ, Integrable l P ∧ Integrable u P ∧
    (∀ᵐ x ∂P, l x ≤ f x ∧ f x ≤ u x) ∧
    b-r ≤ (∫ x, l x ∂P) ∧ (∫ x, u x ∂P) ≤ b+r

theorem Sandwich.mono (hf : Sandwich P f b r) {s : ℝ} (h : r ≤ s) :
    Sandwich P f b s := by
  obtain ⟨l,u,hl,hu,he,h₁,h₂⟩ := hf
  exact ⟨l,u,hl,hu,he,by linarith,by linarith⟩

theorem Sandwich.integrable_and_abs_integral_sub_le (hf : Sandwich P f b r) (hm : Measurable f) :
    Integrable f P ∧ |(∫ x, f x ∂P)-b| ≤ r := by
  obtain ⟨l,u,hl,hu,he,h₁,h₂⟩ := hf
  have hi : Integrable f P := by
    refine (hl.norm.add hu.norm).mono' hm.aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    simp only [Pi.add_apply,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1,neg_le_abs (l x),abs_nonneg (u x)],
      by linarith [hx.2,le_abs_self (u x),abs_nonneg (l x)]⟩
  have ha := h₁.trans (integral_mono_ae hl hi (he.mono fun _ hx => hx.1))
  have hb := (integral_mono_ae hi hu (he.mono fun _ hx => hx.2)).trans h₂
  exact ⟨hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem sandwich_of_gap (hg : Integrable g P) (hh : Integrable h P)
    (he : ∀ᵐ x ∂P, |f x-g x| ≤ h x) (ha : |(∫ x, g x ∂P)-b| ≤ r) :
    Sandwich P f b (r + ∫ x, h x ∂P) := by
  refine ⟨fun x => g x-h x,fun x => g x+h x,hg.sub hh,hg.add hh,?_,?_,?_⟩
  · filter_upwards [he] with x hx
    exact ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  · rw [integral_sub hg hh];linarith [(abs_le.mp ha).1]
  rw [integral_add hg hh];linarith [(abs_le.mp ha).2]

/-- The test `φ` is bounded by one and 1-Lipschitz for the uniform distance. -/
def LipschitzTest {I : Type*} (φ : (I → ℝ) → ℝ) : Prop :=
  (∀ x, |φ x| ≤ 1) ∧ ∀ (x y : I → ℝ) (d : ℝ), 0 ≤ d → (∀ i, |x i-y i| ≤ d) → |φ x-φ y| ≤ d

theorem process_sandwich {I : Type*} {X Y : Ω → I → ℝ} {φ : (I → ℝ) → ℝ}
    (ht : LipschitzTest φ) (hi : Integrable (fun x => φ (Y x)) P) (hh : Integrable h P)
    (he : ∀ᵐ x ∂P, 0 ≤ h x ∧ ∀ i, |X x i-Y x i| ≤ h x)
    (ha : |(∫ x, φ (Y x) ∂P)-b| ≤ r) :
    Sandwich P (fun x => φ (X x)) b (r + ∫ x, h x ∂P) :=
  sandwich_of_gap hi hh (he.mono fun _ hx => ht.2 _ _ _ hx.1 hx.2) ha

end NonparametricBayes.BridgeLimit

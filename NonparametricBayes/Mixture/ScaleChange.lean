/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.DirectionAverage
public import NonparametricBayes.Mixture.PilotRate

/-! # Simultaneous control of a bounded set of bandwidths
GV (2017), Lemma 9.11, pp. 243–244. Scale factors can be
anywhere in a bounded nonnegative interval. The relative
coefficient can be chosen before the bandwidth is sent to zero.
-/
@[expose] public section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [AddCommGroup X] [Module ℝ X]
    [MeasurableAdd₂ X] [MeasurableNeg X] [MeasurableConstSMul ℝ X]
    {μ ν : Measure X} [SFinite μ] [Measure.IsAddRightInvariant μ]
    [IsProbabilityMeasure ν] {p : X → ℝ} {b δ : ℝ}

def ShiftControl (μ ν : Measure X) (p : X → ℝ) (b δ : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (u v : Fin n → X → ℝ), RelativeMoments μ ν p b a u v ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ δ → ∀ᵐ w ∂μ.prod ν, 0 < p w.1 →
      max |p (w.1+t • w.2)-p w.1| |p (w.1-t • w.2)-p w.1| ≤
        ∑ i, t^(a i)*(u i w.1*v i w.2)

omit [AddCommGroup X] [Module ℝ X] [MeasurableAdd₂ X] [MeasurableNeg X]
  [MeasurableConstSMul ℝ X] [SFinite μ] [Measure.IsAddRightInvariant μ] in
theorem RelativeChange.weaken {q q' : X → ℝ} {η η' d d' : ℝ}
    (h : RelativeChange μ p q η d) (hn : ∀ x, 0 ≤ p x)
    (he : q =ᵐ[μ] q') (hη : η ≤ η') (hd : d ≤ d') :
    RelativeChange μ p q' η' d' := by
  obtain ⟨e,hm,hi,hb,hc⟩ := h
  refine ⟨e,hm,hi,?_,hc.trans hd⟩
  filter_upwards [he,hb] with x hx hx'
  rw [← hx]
  exact ⟨hx'.1,hx'.2.trans (add_le_add (mul_le_mul_of_nonneg_right hη (hn x)) le_rfl)⟩

theorem ShiftControl.exists_relativeChange_shiftAverage (h : ShiftControl μ ν p b δ)
    (hp : IsUnitDensity μ p)
    (hn : ∀ x, 0 ≤ p x) (hb : 0 ≤ b) {η A : ℝ}
    (he : 0 < η) (he' : η ≤ 1/2) (ha : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 < s → s*A ≤ δ → ∀ t ∈ Icc (0:ℝ) A,
      RelativeChange μ p (shiftAverage ν (fun z => (s*t) • z) p) η (D*s^b) := by
  obtain ⟨_,a,u,v,hr,ht⟩ := h
  obtain ⟨R,hR,hq⟩ := hr.exists_shift hp hn he he'
  refine ⟨R*A^b,by positivity,?_⟩
  intro s hs hs' t h₀
  have h₁ := mul_nonneg hs.le h₀.1
  have hi := ht (s*t) h₁ ((mul_le_mul_of_nonneg_left h₀.2 hs.le).trans hs')
  obtain ⟨d,hm,hj,hv,he₀⟩ := hq (s*t) h₁ _ (measurable_const_smul (s*t)) hi
  refine ⟨d,hm,hj,hv,he₀.trans ?_⟩
  rw [mul_rpow hs.le h₀.1,mul_comm (s^b),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_le_rpow h₀.1 h₀.2 hb) (by positivity)) hR

end NonparametricBayes

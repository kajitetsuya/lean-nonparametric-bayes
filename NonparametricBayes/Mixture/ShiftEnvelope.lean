/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ShiftLeakage

/-! # Relative bounds for shifted averages from finitely many moments
GV (2017), Lemma 9.11, pp. 243–244. The same integrable charge
controls a family of shifts. The Taylor estimates need only hold
when the original density is positive.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
namespace NonparametricBayes

variable {I X Z : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {p : X → ℝ}
    {u : I → X → ℝ} {v : I → Z → ℝ} {a : I → ℝ} {b η : ℝ}

def RelativeMoments (μ : Measure X) (ν : Measure Z) (p : X → ℝ) (b : ℝ)
    (a : I → ℝ) (u : I → X → ℝ) (v : I → Z → ℝ) : Prop :=
  ∀ i, (0 < a i ∧ a i ≤ b) ∧ Measurable (u i) ∧ Measurable (v i) ∧
    (∀ x, 0 ≤ u i x) ∧ (∀ z, 0 ≤ v i z) ∧
    Integrable (fun x => (u i x/p x)^(b/a i)) (profileLaw μ p) ∧
    Integrable (fun z => (v i z)^(b/a i)) ν

def jointCharge (p : X → ℝ) (η b : ℝ) (a : I → ℝ) (u : I → X → ℝ) (v : I → Z → ℝ)
    (w : X × Z) := totalCharge (p w.1) η b a (fun i => u i w.1*v i w.2)

theorem RelativeMoments.charge [SFinite ν] (h : RelativeMoments μ ν p b a u v)
    (hp : IsUnitDensity μ p) (hn : ∀ x, 0 ≤ p x) (he : 0 < η) :
    Measurable (jointCharge p η b a u v) ∧ Integrable (jointCharge p η b a u v) (μ.prod ν) ∧
      ∀ w, 0 ≤ jointCharge p η b a u v w := by
  refine ⟨?_,hp.integrable_joint_charge he (fun i => (h i).2.2.2.1)
    (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.2.2.1) (fun i => (h i).2.2.2.2.2.2),?_⟩
  · unfold jointCharge totalCharge momentCharge
    refine Finset.measurable_sum _ fun i _ => ?_
    have hu := (h i).2.1
    have hv := (h i).2.2.1
    have hm := hp.1
    fun_prop
  intro w
  exact Finset.sum_nonneg fun i _ => momentCharge_nonneg (hn w.1) (by positivity)
    (mul_nonneg ((h i).2.2.2.1 w.1) ((h i).2.2.2.2.1 w.2))

variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X]
    [SFinite μ] [Measure.IsAddRightInvariant μ] [IsProbabilityMeasure ν]

theorem RelativeMoments.exists_shift (h : RelativeMoments μ ν p b a u v)
    (hp : IsUnitDensity μ p) (hn : ∀ x, 0 ≤ p x) (he : 0 < η) (he' : η ≤ 1/2) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (s : ℝ), 0 ≤ s → ∀ (g : Z → X), Measurable g →
      (∀ᵐ w ∂μ.prod ν, 0 < p w.1 →
        max |p (w.1+g w.2)-p w.1| |p (w.1-g w.2)-p w.1| ≤
          ∑ i, s^(a i)*(u i w.1*v i w.2)) →
      ∃ d : X → ℝ, Measurable d ∧ Integrable d μ ∧
        (∀ᵐ x ∂μ, 0 ≤ d x ∧ |shiftAverage ν g p x-p x| ≤ η*p x+d x) ∧
        (∫ x, d x ∂μ) ≤ R*s^b := by
  let B := jointCharge p η b a u v
  obtain ⟨hm,hi,hb⟩ := h.charge hp hn he
  refine ⟨3*∫ w, B w ∂μ.prod ν,mul_nonneg (by norm_num) (integral_nonneg hb),?_⟩
  intro s hs g hg ht
  have hB : ∀ᵐ w ∂μ.prod ν, 0 ≤ s^b*B w ∧ (0 < p w.1 →
      |p (w.1+g w.2)-p w.1| ≤ η*p w.1+s^b*B w ∧
      |p (w.1-g w.2)-p w.1| ≤ η*p w.1+s^b*B w) := by
    filter_upwards [ht] with w hw
    refine ⟨mul_nonneg (by positivity) (hb w),fun hw' => max_le_iff.mp ((hw hw').trans ?_)⟩
    exact sum_rpow_mul_le_add_totalCharge hw' he hs (fun i => (h i).1)
      (fun i => mul_nonneg ((h i).2.2.2.1 w.1) ((h i).2.2.2.2.1 w.2))
  obtain ⟨d,hd,hj,hf,hR⟩ := hp.exists_shift_change hg hn he' (hi.const_mul (s^b))
    (measurable_const.mul hm) hB
  rw [integral_const_mul] at hR
  exact ⟨d,hd,hj,hf,hR.trans_eq (by unfold B; ring)⟩

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ProjectedCost

/-! # Joint approximants for possibly nonmeasurable processes
GV (2017), Theorem 12.2, pp. 364–365, Each approximation works for every Lipschitz test on the same full event in the product space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit

variable {I Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    {P : Measure Ω} {Q : Measure U} [IsProbabilityMeasure Q]

abbrev GoalMean (I : Type*) := ((I → ℝ) → ℝ) → ℝ

def JointBound (P : Measure Ω) (Q : Measure U) (Y : Ω × U → I → ℝ)
    (b : GoalMean I) (r : Ω → ℝ≥0∞) :=
  ∃ (B : ((I → ℝ) → ℝ) → Ω × U → ℝ) (J : Ω × U → ℝ),
    Measurable J ∧
    (∀ φ, LipschitzTest φ → Measurable (B φ) ∧ ∀ p, |B φ p| ≤ 1) ∧
    (∀ᵐ p ∂P.prod Q, ∀ φ, LipschitzTest φ → |φ (Y p)-B φ p| ≤ J p) ∧
    ∀ᵐ x ∂P, Integrable (fun u => J (x,u)) Q ∧
      ∀ φ, LipschitzTest φ →
        ENNReal.ofReal (|(∫ u, B φ (x,u) ∂Q)-b φ| + (∫ u, J (x,u) ∂Q)) ≤ r x

theorem JointBound.ae_sandwich_sections {Y : Ω × U → I → ℝ} {b : GoalMean I} {r : Ω → ℝ≥0∞}
    (h : JointBound P Q Y b r) :
    ∀ᵐ x ∂P, ∀ ε : ℝ, 0 < ε → r x ≤ ENNReal.ofReal ε →
      ∀ φ, LipschitzTest φ → Sandwich Q (fun u => φ (Y (x,u))) (b φ) ε := by
  obtain ⟨B,J,_,hb,hh,hr⟩ := h
  filter_upwards [Measure.ae_ae_of_ae_prod hh,hr] with x hx h₁
  intro ε he hl φ hφ
  have hi : Integrable (fun u => B φ (x,u)) Q :=
    Integrable.of_bound ((hb φ hφ).1.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun u => (Real.norm_eq_abs _).trans_le ((hb φ hφ).2 _))
  have hu := sandwich_of_gap hi h₁.1 (hx.mono fun _ h => h φ hφ)
    (le_refl |(∫ u, B φ (x,u) ∂Q)-b φ|)
  exact hu.mono ((ENNReal.ofReal_le_ofReal_iff he.le).mp ((h₁.2 φ hφ).trans hl))

theorem JointBound.exists_width {Y : Ω × U → I → ℝ} {b : GoalMean I} {r : Ω → ℝ≥0∞}
    (h : JointBound P Q Y b r) {φ : (I → ℝ) → ℝ} (hφ : LipschitzTest φ) :
    ∃ l u : Ω × U → ℝ, Measurable l ∧ Measurable u ∧
      (∀ᵐ p ∂P.prod Q, l p ≤ φ (Y p) ∧ φ (Y p) ≤ u p) ∧
      ∀ᵐ x ∂P, (∫⁻ v, ENNReal.ofReal (u (x,v)-l (x,v)) ∂Q) ≤ 2*r x := by
  obtain ⟨B,J,hj,hb,hh,hr⟩ := h
  refine ⟨fun p => B φ p-J p,fun p => B φ p+J p,(hb _ hφ).1.sub hj,(hb _ hφ).1.add hj,?_,?_⟩
  · filter_upwards [hh] with p hp
    exact ⟨by linarith [(abs_le.mp (hp _ hφ)).1],by linarith [(abs_le.mp (hp _ hφ)).2]⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hh,hr] with x hx h₁
  have he : ∀ᵐ v ∂Q, 0 ≤ J (x,v) := hx.mono fun _ h => (abs_nonneg _).trans (h φ hφ)
  have hw (v : U) : B φ (x,v)+J (x,v)-(B φ (x,v)-J (x,v)) = 2*J (x,v) := by ring
  simp_rw [hw,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ← ofReal_integral_eq_lintegral_ofReal h₁.1 he]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left
    (abs_nonneg _))).trans (h₁.2 φ hφ)) _

end NonparametricBayes.OuterTest

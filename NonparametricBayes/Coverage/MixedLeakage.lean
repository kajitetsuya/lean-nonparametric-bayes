/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveMixture

/-! # Paying for residual labels under hierarchical Bayes
Rousseau and Szabó, arXiv:1609.05067v4, Condition H and Theorem 1, PDF pp. 8 and 11–12. The posterior label weights depend on the data. Prior expectation bounds are taken before normalizing.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Y} [IsProbabilityMeasure P] {ρ : ℕ → Measure X}
    [∀ i, IsProbabilityMeasure (ρ i)] {f : Y → X → ℝ≥0∞} {w : ℕ → ℝ≥0∞}
    {A : ℕ → Set X}

def weightedLoss (ρ : ℕ → Measure X) (w : ℕ → ℝ≥0∞)
    (f : Y → X → ℝ≥0∞) (A : ℕ → Set X) (y : Y) :=
  ∑' i, w i * portion (ρ i) f (A i) y

theorem lintegral_weightedLoss_le_tsum_measure (hw : Measurable (Function.uncurry f))
    (he : ∀ i, ∀ x ∈ A i, (∫⁻ y, f y x ∂P) ≤ 1) (ha : ∀ i, MeasurableSet (A i)) :
    (∫⁻ y, weightedLoss ρ w f A y ∂P) ≤ ∑' i, w i*ρ i (A i) := by
  have hm (i) : Measurable (portion (ρ i) f (A i)) := hw.lintegral_prod_right
  unfold weightedLoss
  rw [lintegral_tsum (f := fun i y => w i * portion (ρ i) f (A i) y) (fun i => (measurable_const.mul (hm i)).aemeasurable)]
  refine tsum_le_tsum fun i => ?_
  rw [lintegral_const_mul _ (hm i)]
  exact mul_le_mul' le_rfl (lintegral_portion_le_measure (w := fun _ => f) hw (he i) (ha i))

omit [MeasurableSpace Y] [∀ i, IsProbabilityMeasure (ρ i)] in
theorem tsum_modelWeights_eq_weightedLoss (ha : ∀ i, MeasurableSet (A i)) (y : Y)
    (hf : ∀ i, evidence (ρ i) f y < ∞) :
    (∑' i, modelWeights ρ w (f y) i*weightedUpdate (ρ i) (f y) (ρ i) (A i)) =
      weightedLoss ρ w f A y / evidence (mix w ρ) f y := by
  rw [weightedLoss,div_eq_mul_inv,← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [portion,← evidence_mul_update_eq (F := ρ i) (ha i) (hf i)]
  unfold modelWeights price evidence
  rw [div_eq_mul_inv]
  ac_rfl

theorem weighted_tail_le {p b : ℝ≥0∞}
    (hp : p ∈ Ioo (0:ℝ≥0∞) ∞) (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    (hw : Measurable (Function.uncurry f))
    (he : ∀ i, ∀ x ∈ A i, (∫⁻ y, f y x ∂P) ≤ 1) (ha : ∀ i, MeasurableSet (A i))
    (hf : ∀ᵐ y ∂P, ∀ i, evidence (ρ i) f y < ∞) :
    P {y | p ≤ ∑' i, modelWeights ρ w (f y) i*weightedUpdate (ρ i) (f y) (ρ i) (A i)} ≤
      P {y | evidence (mix w ρ) f y < b} + (∑' i, w i*ρ i (A i))/(p*b) := by
  have hm (i) : Measurable (portion (ρ i) f (A i)) := hw.lintegral_prod_right
  have hg : Measurable (weightedLoss ρ w f A) := Measurable.tsum fun i =>
    measurable_const.mul (hm i)
  have hh := meas_ge_le_lintegral_div (μ := P) hg.aemeasurable
    (ENNReal.mul_pos hp.1.ne' hb.1.ne').ne' (ENNReal.mul_lt_top hp.2 hb.2).ne
  have h₀ := lintegral_weightedLoss_le_tsum_measure (w := w) (ρ := ρ) hw he ha
  have ht := mul_le_mul' h₀ (le_refl ((p*b)⁻¹))
  simp only [← div_eq_mul_inv] at ht
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl (hh.trans ht)))
  filter_upwards [hf] with y hy h
  rcases lt_or_ge (evidence (mix w ρ) f y) b with h₁|h₁
  · exact Or.inl h₁
  right
  have hu := (hb.1.trans_le h₁).ne'
  have hx : p ≤ weightedLoss ρ w f A y/evidence (mix w ρ) f y :=
    le_trans h (tsum_modelWeights_eq_weightedLoss (ρ := ρ) (w := w) ha y hy).le
  by_cases hn : evidence (mix w ρ) f y = ⊤
  · rw [hn,ENNReal.div_top] at hx
    exact (hp.1.not_ge hx).elim
  exact (mul_le_mul' le_rfl h₁).trans ((ENNReal.le_div_iff_mul_le
    (Or.inl hu) (Or.inl hn)).mp hx)

end NonparametricBayes.SieveCoverage

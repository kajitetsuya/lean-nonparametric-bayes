/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SignalPrior

/-! # Full conditional mass near the truth
Han, arXiv:1704.07513v3, Assumption C, (2.7), PDF p. 7. The center in every model
is chosen for the fixed truth zero. The expensive component has
a large squared radius and the other components use the exact truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

variable {N : ℕ} {n t : ℝ}

theorem prior_event_eq_one (hN : 0 < N) {A : Set Signal} (ha : MeasurableSet A)
    (hl : ∀ i, live N i ∈ A) : (prior N 1).real A = 1 := by
  have := isProbabilityMeasure_prior hN zero_le_one le_rfl
  have he := prior_integral N zero_le_one le_rfl (A.indicator (1 : Signal → ℝ))
  rw [integral_indicator_one ha] at he
  simp only [sub_self,zero_mul,zero_add,one_mul,indicator_of_mem (hl _),Pi.one_apply,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  exact he.trans (div_self (by positivity))

theorem measureReal_component_eq_one (hN : 0 < N) (hn : 0 < n) (hs : n ≤ N) (ht : 2 ≤ t) (m : Label)
    :
    (component N m).real {f | f ∈ model m ∧ (loss N f 0)^2 ≤ price t m/n} = 1 := by
  have hc := (loss_continuous N).comp (continuous_id.prodMk (continuous_const (y := (0:Signal))))
  have hm : MeasurableSet {f | f ∈ model m ∧ (loss N f 0)^2 ≤ price t m/n} :=
    (measurableSet_model m).inter (measurableSet_le (hc.measurable.pow_const 2) measurable_const)
  unfold component
  split
  · next he =>
    subst m
    refine prior_event_eq_one hN hm fun i => ⟨live_mem _,?_⟩
    rw [loss_eq_two,le_div_iff₀ hn]
    simp only [price,size,heavy,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]
    nlinarith
  let A := {f | f ∈ model m ∧ (loss N f 0)^2 ≤ price t m/n}
  have hz : (0 : Signal) ∈ A := by
    refine ⟨truth_mem _,?_⟩
    rw [loss_self]
    have he := price_ge (by linarith : 0 ≤ t) m
    norm_num
    exact div_nonneg (by linarith) hn.le
  have := isProbabilityMeasure_prior hN (le_refl 0) zero_le_one
  have he := prior_integral N (le_refl 0) zero_le_one (A.indicator (1 : Signal → ℝ))
  rw [integral_indicator_one hm] at he
  simpa [indicator_of_mem hz] using he

end NonparametricBayes.LatticeCounterexample

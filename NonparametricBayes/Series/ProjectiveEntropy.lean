/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.EntropyTransfer
public import NonparametricBayes.Contraction.Product
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Probability.ProductMeasure

/-! # Domination from bounded finite-dimensional relative entropy
GV (2017), §1.3, pp. 6–7 and Theorem 9.21, p. 257. A finite
information budget on a generating algebra transfers posterior
versions to the external law, without an infinite product density.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set MeasurableSpace
open scoped ENNReal symmDiff
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem measure_le_klDiv (A : Set X) (hA : MeasurableSet A) (n : ℕ) :
    n * P A ≤ klDiv P Q + (1 + ENNReal.ofReal (Real.exp n) * Q A) := by
  let f := A.indicator (fun _ => (n:ℝ≥0∞))
  have hm : Measurable f := measurable_const.indicator hA
  have he := lintegral_le_klDiv P Q hm
  unfold f at he
  rw [lintegral_indicator hA,setLIntegral_const] at he
  refine he.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∫⁻ x, 1 + A.indicator (fun _ => ENNReal.ofReal (Real.exp n)) x ∂Q := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx,indicator_of_mem hx]
        simp [expLoss]
      rw [indicator_of_notMem hx,indicator_of_notMem hx]
      simp [expLoss]
    _ = _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,
        lintegral_indicator hA,setLIntegral_const,one_mul]

theorem absolutelyContinuous_of_event_budget {C : Set (Set X)} (hr : IsSetRing C)
    (hu : univ ∈ C) (hc : ‹MeasurableSpace X› = generateFrom C)
    {B : ℝ≥0∞} (hb : B ≠ ∞)
    (h : ∀ t ∈ C, ∀ n : ℕ, n * P t ≤ B + (1 + ENNReal.ofReal (Real.exp n)* Q t)) :
    P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  by_contra hp
  have hsup : (⨆ n : ℕ, (n : ℝ≥0∞)) = ∞ := by
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_gt (⨆ n : ℕ, (n : ℝ≥0∞)).toReal
    have hh := ENNReal.toReal_mono hn (le_iSup (fun n : ℕ => (n:ℝ≥0∞)) k)
    rw [ENNReal.toReal_natCast] at hh
    exact hk.not_ge hh
  have he : (⨆ n : ℕ, (n:ℝ≥0∞) * P s) ≤ B + (1+1) + 1 := by
    refine iSup_le fun n => ?_
    let d := ENNReal.ofReal (Real.exp (-(n:ℝ)))
    let u := ENNReal.ofReal (Real.exp (n:ℝ))
    have hd : 0 < d := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hC : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ (P+Q) (⋃₀ D)ᶜ = 0 :=
      ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hu,by simp⟩
    obtain ⟨t,ht,hts⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hr hC hc hs hd
    rw [add_apply] at hts
    have h1 : Q t ≤ d := by
      calc
        _ ≤ Q (t ∆ s ∪ s) := measure_mono (by grind)
        _ ≤ _ := (measure_union_le _ _).trans (by rw [hz,add_zero];exact le_add_self.trans hts.le)
    have h2 : P s ≤ P t + d := by
      calc
        _ ≤ P (t ∪ (t ∆ s)) := measure_mono (by grind)
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl (le_self_add.trans hts.le))
    have hy : u * d = 1 := by
      unfold u d
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,
        Real.exp_zero,ENNReal.ofReal_one]
    have hn : (n:ℝ≥0∞) ≤ u := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp n])
    apply (mul_le_mul' le_rfl h2).trans
    rw [mul_add]
    exact add_le_add ((h t ht n).trans (add_le_add le_rfl
      (add_le_add le_rfl ((mul_le_mul' le_rfl h1).trans_eq hy))))
      ((mul_le_mul' hn le_rfl).trans_eq hy)
  rw [← ENNReal.iSup_mul,hsup,ENNReal.top_mul hp] at he
  exact (show B+(1+1)+1 < (∞ : ℝ≥0∞) by finiteness).not_ge he

theorem absolutelyContinuous_projective {ι : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {P Q : Measure (∀ i, Y i)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0∞} (hb : B ≠ ∞)
    (h : ∀ I : Finset ι, klDiv (P.map I.restrict) (Q.map I.restrict) ≤ B) :
    P ≪ Q := by
  have hr : IsSetRing (measurableCylinders Y) :=
    ⟨empty_mem_measurableCylinders _,fun _ _ => union_mem_measurableCylinders,
      fun _ _ => sdiff_mem_measurableCylinders⟩
  refine absolutelyContinuous_of_event_budget hr (univ_mem_measurableCylinders _)
      generateFrom_measurableCylinders.symm hb ?_
  intro t ht n
  obtain ⟨I,s,hs,rfl⟩ := (mem_measurableCylinders t).mp ht
  let _ : IsProbabilityMeasure (P.map I.restrict) := ⟨by
    rw [Measure.map_apply (Finset.measurable_restrict I) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let _ : IsProbabilityMeasure (Q.map I.restrict) := ⟨by
    rw [Measure.map_apply (Finset.measurable_restrict I) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hu := (measure_le_klDiv (P := P.map I.restrict) (Q := Q.map I.restrict) s hs n).trans
    (add_le_add (h I) le_rfl)
  rw [Measure.map_apply (Finset.measurable_restrict I) hs,Measure.map_apply (Finset.measurable_restrict I) hs] at hu
  exact hu

end NonparametricBayes

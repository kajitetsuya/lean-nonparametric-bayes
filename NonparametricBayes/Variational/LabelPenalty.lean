/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.ComponentEntropy
public import NonparametricBayes.Variational.RecoverParameter
public import Mathlib.Probability.UniformOn

/-! # The exact entropy cost of a disjoint label
Nieman and Szabó, arXiv:2504.03321v1, (7), PDF p. 5.
A single separating event is enough to evaluate the mixture
KL for proposals absolutely continuous within the component.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ : Type*} [MeasurableSpace Θ] {Q S R : Measure Θ}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure S] [IsProbabilityMeasure R]

theorem llr_ae_eq_llr {A : Set Θ} (ha : MeasurableSet A) (hq : Q ≪ S)
    (hm : ∀ᵐ x ∂Q, x ∈ A)
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) (h : R.restrict A = z • S) :
    llr Q R =ᵐ[Q] fun x => llr Q S x - log z.toReal := by
  have hr : Q ≪ R := ((hq.smul_right hz.1.ne').trans
    (show z • S ≪ R by rw [← h];exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
  have ht := Measure.rnDeriv_restrict R Q ha
  rw [h] at ht
  filter_upwards [ht,Measure.rnDeriv_smul_left_of_ne_top' S Q hz.2.ne,hm,
    exp_neg_llr hq,exp_neg_llr hr] with x hx hs hxA h₁ h₂
  rw [indicator_of_mem hxA,hs,Pi.smul_apply,smul_eq_mul] at hx
  have he : exp (-llr Q R x) = exp (log z.toReal + -llr Q S x) := by
    rw [exp_add,exp_log (ENNReal.toReal_pos hz.1.ne' hz.2.ne)]
    change exp (-llr Q S x) = (S.rnDeriv Q x).toReal at h₁
    change exp (-llr Q R x) = (R.rnDeriv Q x).toReal at h₂
    rw [h₁,h₂,← hx,ENNReal.toReal_mul]
  linarith [exp_injective he]

theorem klDiv_ne_top_and_toReal_klDiv_eq {A : Set Θ} (ha : MeasurableSet A) (hq : klDiv Q S ≠ ∞)
    (hm : ∀ᵐ x ∂Q, x ∈ A)
    {z : ℝ≥0∞} (hz : z ∈ Ioo (0:ℝ≥0∞) ∞) (h : R.restrict A = z • S) :
    klDiv Q R ≠ ∞ ∧ (klDiv Q R).toReal = (klDiv Q S).toReal - log z.toReal := by
  obtain ⟨hq',hi⟩ := klDiv_ne_top_iff.mp hq
  have hr : Q ≪ R := (hq'.smul_right hz.1.ne').trans
    (by rw [← h];exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have he := llr_ae_eq_llr ha hq' hm hz h
  have ht := (hi.sub (integrable_const (log z.toReal))).congr he.symm
  refine ⟨klDiv_ne_top hr ht,?_⟩
  rw [toReal_klDiv_of_measure_eq hr (by simp),toReal_klDiv_of_measure_eq hq' (by simp),
    integral_congr_ae he,integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]

theorem measure_uniformOn_eq_inv_card (j : J) :
    uniformOn univ {j} = (Fintype.card J : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ,Measure.count_singleton,one_div]

theorem uniform_label_kl (j : J) (hq : klDiv Q S ≠ ∞) :
    let _ : Nonempty J := ⟨j⟩
    klDiv (Q.map (Prod.mk j)) ((uniformOn univ).prod S) ≠ ∞ ∧
      (klDiv (Q.map (Prod.mk j)) ((uniformOn univ).prod S)).toReal =
        (klDiv Q S).toReal + log (Fintype.card J) := by
  intro hj
  have hm : Measurable (Prod.mk j : Θ → J × Θ) := measurable_prodMk_left
  have hp : IsProbabilityMeasure (Q.map (Prod.mk j)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ];simp⟩
  have hs : IsProbabilityMeasure (S.map (Prod.mk j)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ];simp⟩
  have he : klDiv (Q.map (Prod.mk j)) (S.map (Prod.mk j)) = klDiv Q S :=
    kl_map_recover hm measurable_snd (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  have ha : MeasurableSet ({j} ×ˢ (univ : Set Θ)) :=
    (measurableSet_singleton j).prod MeasurableSet.univ
  have hv : ∀ᵐ x ∂Q.map (Prod.mk j), x ∈ ({j} ×ˢ univ) :=
    ae_map_iff hm.aemeasurable ha |>.mpr (ae_of_all _ fun _ => ⟨rfl,mem_univ _⟩)
  have hz : (Fintype.card J:ℝ≥0∞)⁻¹ ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.inv_pos.mpr (by finiteness),ENNReal.inv_lt_top.mpr (by positivity)⟩
  have hu : ((uniformOn (univ : Set J)).prod S).restrict ({j} ×ˢ univ) =
      (Fintype.card J:ℝ≥0∞)⁻¹ • S.map (Prod.mk j) := by
    rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_singleton,
        measure_uniformOn_eq_inv_card,
      Measure.prod_smul_left,Measure.dirac_prod]
  have ht := klDiv_ne_top_and_toReal_klDiv_eq ha (he.symm ▸ hq) hv hz hu
  rwa [he,ENNReal.toReal_inv,ENNReal.toReal_natCast,Real.log_inv,sub_neg_eq_add] at ht

end NonparametricBayes

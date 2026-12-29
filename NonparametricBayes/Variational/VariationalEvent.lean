/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.ComponentEntropy

/-! # Event transfer for a selected variational approximation
Nieman and Szabó, arXiv:2504.03321v1, Theorem 2, PDF p. 8
and (54)–(57), pp. 23–24. An exceptional-data event and a
single data-dependent comparison kernel suffice. The ELBO
must refer to the same unnormalized target for both proposals.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

theorem ofReal_mul_measure_le_klDiv (Q R : Measure Θ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R]
    {A : Set Θ} (ha : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t * Q A ≤ klDiv Q R + (1 + ENNReal.ofReal (exp t)*R A) := by
  let d := A.indicator (fun _ => ENNReal.ofReal t)
  have hd : Measurable d := measurable_const.indicator ha
  have he : (∫⁻ x, d x ∂Q) = ENNReal.ofReal t * Q A := by
    unfold d
    rw [lintegral_indicator ha,setLIntegral_const]
  rw [← he]
  refine (lintegral_le_klDiv Q R hd).trans (add_le_add le_rfl ?_)
  let g := A.indicator (fun _ => ENNReal.ofReal (exp t))
  refine le_trans (b := ∫⁻ x, 1+g x ∂R) (lintegral_mono fun x => ?_) ?_
  · by_cases hx : x ∈ A
    · rw [show d x = ENNReal.ofReal t from indicator_of_mem hx _,
        show g x = ENNReal.ofReal (exp t) from indicator_of_mem hx _,expLoss,
        ite_eq_right ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht]
      exact le_add_self
    simp [g,d,hx,expLoss]
  unfold g
  rw [lintegral_add_left measurable_const,lintegral_one,measure_univ,lintegral_indicator ha,
    setLIntegral_const]

theorem restricted_mass_le {P : Measure X} [IsProbabilityMeasure P] (G : Set X)
    {f : X → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ x, f x ≤ k) :
    (∫⁻ x in G, f x ∂P) ≤ k := by
  refine (lintegral_mono h).trans ?_
  rw [setLIntegral_const]
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

variable {P : Measure X} [IsProbabilityMeasure P]
    {R Q S V : Kernel X Θ} [IsMarkovKernel R] [IsMarkovKernel Q]
    [IsMarkovKernel S] [IsMarkovKernel V] {A : Set Θ} {G : Set X}

theorem selected_event_le (ha : MeasurableSet A) (hg : MeasurableSet G)
    {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (h : ∀ᵐ x ∂P.restrict G, ∃ z : ℝ≥0∞, z ∈ Ioo (0:ℝ≥0∞) ∞ ∧
      variationalValue (Q x) (z • R x) ≤ variationalValue (V x) (z • R x) ∧
      ENNReal.ofReal (exp (-u)) • S x ≤ R x) :
    (∫⁻ x, V x A ∂P) ≤
      ((∫⁻ x, klDiv (Q x) (S x) ∂P) + ENNReal.ofReal u +
        (1+ENNReal.ofReal (exp t)*(∫⁻ x in G, R x A ∂P))) / ENNReal.ofReal t + P Gᶜ := by
  rw [← lintegral_add_compl (fun x => V x A) hg]
  refine add_le_add ?_ ((lintegral_mono fun _ => prob_le_one).trans (by rw [setLIntegral_const,one_mul]))
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ht).ne')
    (.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : (∫⁻ x in G, ENNReal.ofReal t * V x A ∂P) ≤
      ∫⁻ x in G, klDiv (Q x) (S x) + ENNReal.ofReal u +
        (1+ENNReal.ofReal (exp t)*R x A) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    obtain ⟨z,hz,hv,hs⟩ := hx
    exact (ofReal_mul_measure_le_klDiv (V x) (R x) ha ht.le).trans
      (add_le_add (selected_component_kl_le hz hv hs hu) le_rfl)
  refine he.trans ?_
  have hm : Measurable (fun x => 1+ENNReal.ofReal (exp t)*R x A) :=
    measurable_const.add (measurable_const.mul (R.measurable_coe ha))
  rw [lintegral_add_right _ hm,lintegral_add_right _ measurable_const,
    lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add (add_le_add (setLIntegral_le_lintegral G _)
    (restricted_mass_le G fun _ => le_rfl)) (add_le_add (restricted_mass_le G fun _ => le_rfl) le_rfl)

end NonparametricBayes

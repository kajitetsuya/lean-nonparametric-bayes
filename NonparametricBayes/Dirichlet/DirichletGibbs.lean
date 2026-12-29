/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ConditionalUpdate
public import NonparametricBayes.Dirichlet.SamplePosterior

/-! # Gibbs full conditionals in a Dirichlet mixture
GV (2017), Theorem 5.3, (5.4)–(5.6), pp. 104–105.
Keep all other labels in a vector and a selected label separate.
The joint likelihood of all other observations may be any
nonnegative measurable function of their labels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- Delete a specified coordinate and pair the remainder with its value. -/
def splitLabel {n : ℕ} (i : Fin (n+1)) (X : Type*) [MeasurableSpace X] :
    (Fin (n+1) → X) ≃ᵐ ((Fin n → X) × X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).trans MeasurableEquiv.prodComm

omit [IsProbabilityMeasure D] in
theorem map_splitLabel_eq_bind {n : ℕ} (i : Fin (n+1)) :
    ((sampleIID X (n+1) ∘ₘ D).map (splitLabel i X)) =
      (sampleIID X n ×ₖ sampleOnce X) ∘ₘ D := by
  have he (p : ProbabilityMeasure X) :
      (sampleIID X (n+1) p).map (splitLabel i X) = (sampleIID X n ×ₖ sampleOnce X) p := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
    change (Measure.pi (fun _ : Fin (n+1) => (p : Measure X))).map (Prod.swap ∘ e) = _
    rw [← Measure.map_map measurable_swap e.measurable,Kernel.prod_apply]
    unfold e
    rw [(measurePreserving_piFinSuccAbove (fun _ => (p : Measure X)) i).map_eq,Measure.prod_swap]
    rfl
  ext s hs
  rw [Measure.map_apply (splitLabel i X).measurable hs,
    Measure.bind_apply ((splitLabel i X).measurable hs) (sampleIID X (n+1)).aemeasurable,
    Measure.bind_apply hs (sampleIID X n ×ₖ sampleOnce X).aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [← he p,Measure.map_apply (splitLabel i X).measurable hs]

omit [IsFiniteMeasure α] in
theorem updated_base_integral_eq {I : Type*} [Fintype I] (y : I → X)
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, w x ∂(α + ∑ i, Measure.dirac (y i))) =
      (∫⁻ x, w x ∂α) + ∑ i, w (y i) := by
  rw [lintegral_add_measure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac' _ hw]

theorem measure_weightedUpdate_eq {I : Type*} [Fintype I] (y : I → X)
    {Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure Q]
    (hq : IsDirichletProcess (α + ∑ i, Measure.dirac (y i)) Q)
    {w : X → ℝ≥0∞} (hw : Measurable w)
    (hz : (∫⁻ x, w x ∂α) + ∑ i, w (y i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Measure X) {A : Set X} (hA : MeasurableSet A) :
    weightedUpdate (sampleOnce X ∘ₘ Q) w F A =
      ((∫⁻ x in A, w x ∂α) + ∑ i, A.indicator w (y i)) /
        ((∫⁻ x, w x ∂α) + ∑ i, w (y i)) := by
  let β := α + ∑ i, Measure.dirac (y i)
  let c := (β univ)⁻¹
  have hc : c ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.inv_pos.mpr (measure_ne_top _ _), ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hq.1)⟩
  have he : sampleOnce X ∘ₘ Q = c • β := by
    ext s hs
    rw [hq.measure_bind_sampleOnce_eq hs,smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  have ht : (∫⁻ x, w x ∂(c • β)) ∈ Ioo (0:ℝ≥0∞) ∞ := by
    rw [lintegral_smul_measure,smul_eq_mul,updated_base_integral_eq y hw]
    exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero hc.1.ne' hz.1.ne'),ENNReal.mul_lt_top hc.2 hz.2⟩
  rw [he,weightedUpdate_apply ht hA,← lintegral_indicator hA,lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul,ENNReal.mul_div_mul_left _ _ hc.1.ne' hc.2.ne,
    updated_base_integral_eq y hw,updated_base_integral_eq y (hw.indicator hA),lintegral_indicator
      hA]

theorem IsDirichletProcess.gibbs (h : IsDirichletProcess α D) {n : ℕ} (i : Fin (n+1))
    {v : (Fin n → X) → ℝ≥0∞} {w : X → ℝ≥0∞} (hv : Measurable v) (hw : Measurable w)
    (hf : (∫⁻ z, v z.1 * w z.2 ∂((sampleIID X (n+1) ∘ₘ D).map (splitLabel i X))) < ∞) :
    let J := ((sampleIID X (n+1) ∘ₘ D).map (splitLabel i X)).withDensity (fun z => v z.1 * w z.2)
    ∃ (G : Kernel (Fin n → X) X) (_ : IsMarkovKernel G), J.fst ⊗ₘ G = J ∧
      ∀ y, (∫⁻ x, w x ∂α) + ∑ j, w (y j) ∈ Ioo (0:ℝ≥0∞) ∞ →
        ∀ A, MeasurableSet A → G y A =
          ((∫⁻ x in A, w x ∂α) + ∑ j, A.indicator w (y j)) /
            ((∫⁻ x, w x ∂α) + ∑ j, w (y j)) := by
  obtain ⟨R,hR,hp,hq⟩ := h.posterior_iid n
  rw [map_splitLabel_eq_bind,hp.bind_prod_eq_compProd_bind] at hf ⊢
  refine ⟨conditionalUpdate (sampleOnce X ∘ₖ R) hw, inferInstance,
    compProd_fst_withDensity_eq_withDensity_compProd hv hw hf,?_⟩
  intro y hy A hA
  change weightedUpdate ((sampleOnce X ∘ₖ R) y) w _ _ = _
  rw [Kernel.comp_apply]
  exact measure_weightedUpdate_eq y (hq y) hw hy _ hA

end NonparametricBayes

/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletGibbs
public import NonparametricBayes.Contraction.Product

/-! # Dirichlet mixed moments by deletion
GV (2017), Proposition 4.7, p. 65 and Proposition 5.2, pp. 103–104.
A distinguished observation either contributes a new block or
joins an existing observation. All weights may be unbounded.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {n : ℕ}

def dpProduct (f : Fin n → X → ℝ≥0∞) (p : ProbabilityMeasure X) : ℝ≥0∞ :=
  ∏ i, ∫⁻ x, f i x ∂(p : Measure X)

theorem dpProduct_measurable {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (dpProduct f) :=
  Finset.measurable_prod _ fun i _ => (hf i).lintegral_kernel (κ := sampleOnce X)

omit [IsProbabilityMeasure D] in
theorem dpProduct_integral {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ p, dpProduct f p ∂D) = ∫⁻ y, ∏ i, f i (y i) ∂(sampleIID X n ∘ₘ D) := by
  have hm : Measurable (fun y : Fin n → X => ∏ i, f i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [Measure.lintegral_bind (sampleIID X n).aemeasurable hm.aemeasurable]
  exact lintegral_congr fun p => (lintegral_pi_prod (P := fun _ : Fin n => (p : Measure X)) hf).symm

def joinFactor (g : X → ℝ≥0∞) (f : Fin n → X → ℝ≥0∞) (i j : Fin n) (x : X) :=
  (if j = i then g x else 1) * f j x

theorem joinFactor_measurable {g : X → ℝ≥0∞} {f : Fin n → X → ℝ≥0∞}
    (hg : Measurable g) (hf : ∀ i, Measurable (f i)) (i j : Fin n) :
    Measurable (joinFactor g f i j) := by
  change Measurable (fun x => (if j = i then g x else 1) * f j x)
  by_cases h : j = i
  · simpa only [h,ite_true] using
      (show Measurable (fun x => g x * f j x) from hg.mul (hf j))
  simp only [h,ite_false,one_mul]
  exact hf _

omit [MeasurableSpace X] in
theorem joinFactor_prod (g : X → ℝ≥0∞) (f : Fin n → X → ℝ≥0∞)
    (i : Fin n) (y : Fin n → X) :
    (∏ j, joinFactor g f i j (y j)) = g (y i) * ∏ j, f j (y j) := by
  unfold joinFactor
  rw [Finset.prod_mul_distrib]
  simp

theorem IsDirichletProcess.integral_predictive_eq (h : IsDirichletProcess α D)
    (g : X → ℝ≥0∞) :
    α univ * (∫⁻ x, g x ∂(sampleOnce X ∘ₘ D)) = ∫⁻ x, g x ∂α := by
  have he : sampleOnce X ∘ₘ D = (α univ)⁻¹ • α := by
    ext s hs
    rw [h.measure_bind_sampleOnce_eq hs, smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  rw [he,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel h.1 (measure_ne_top _ _),one_mul]

theorem IsDirichletProcess.product_delete_eq (h : IsDirichletProcess α D)
    {g : X → ℝ≥0∞} {f : Fin n → X → ℝ≥0∞}
    (hg : Measurable g) (hf : ∀ i, Measurable (f i)) :
    (α univ + n) * (∫⁻ p, dpProduct (Fin.cons g f) p ∂D) =
      (∫⁻ x, g x ∂α) * (∫⁻ p, dpProduct f p ∂D) +
      ∑ i, ∫⁻ p, dpProduct (joinFactor g f i) p ∂D := by
  obtain ⟨R,hR,hp,hq⟩ := h.posterior_iid n
  let F := fun y : Fin n → X => ∏ i, f i (y i)
  have hm : Measurable F := Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have he : (∫⁻ p, dpProduct (Fin.cons g f) p ∂D) =
      ∫⁻ z, g z.2 * F z.1 ∂((sampleIID X n ×ₖ sampleOnce X) ∘ₘ D) := by
    have hu : Measurable (fun z : (Fin n → X) × X => g z.2 * F z.1) :=
      (hg.comp measurable_snd).mul (hm.comp measurable_fst)
    rw [← map_splitLabel_eq_bind (0 : Fin (n+1)),
      lintegral_map hu (splitLabel 0 X).measurable]
    have hall (i) : Measurable ((Fin.cons g f : Fin (n+1) → X → ℝ≥0∞) i) := by
      cases i using Fin.cases
      · simpa using hg
      · rename_i j;simpa using hf j
    rw [dpProduct_integral hall]
    refine lintegral_congr fun y => ?_
    change _ = g ((prependEquiv X n).symm y).2 * F ((prependEquiv X n).symm y).1
    rw [prependEquiv_symm,Fin.prod_univ_succ]
    simp [F]
  rw [he,hp.bind_prod_eq_compProd_bind,Measure.lintegral_compProd
    (show Measurable (fun z : (Fin n → X) × X => g z.2 * F z.1) from
      (hg.comp measurable_snd).mul (hm.comp measurable_fst)),← lintegral_const_mul' _ _ (by finiteness)]
  have hi (y : Fin n → X) :
      (α univ+n) * ∫⁻ x, g x * F y ∂(sampleOnce X ∘ₖ R) y =
      (∫⁻ x, g x ∂α) * F y + ∑ i, g (y i) * F y := by
    have hu := (hq y).integral_predictive_eq g
    rw [updated_base_integral_eq y hg] at hu
    simp only [add_apply,sum_apply,measure_univ,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
    rw [Kernel.comp_apply,lintegral_mul_const _ hg,← mul_assoc,hu,add_mul,Finset.sum_mul]
  simp_rw [hi]
  have hj (i : Fin n) : Measurable (fun y : Fin n → X => g (y i) * F y) :=
    (hg.comp (measurable_pi_apply i)).mul hm
  rw [lintegral_add_left (show Measurable (fun y => (∫⁻ x, g x ∂α) * F y) from measurable_const.mul hm),
    lintegral_const_mul _ hm,lintegral_finsetSum _ (fun i _ => hj i),dpProduct_integral hf]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [dpProduct_integral (joinFactor_measurable hg hf i)]
    exact lintegral_congr fun y => (joinFactor_prod g f i y).symm

end NonparametricBayes

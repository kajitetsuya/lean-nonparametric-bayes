/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.StableSynthesis
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Energy of a localized synthesis operator
GV (2017), Lemma E.6 and (E.14), pp. 552–553.
The estimate allows signed basis elements. A uniform bound
on the sum of absolute values replaces a support count.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    {B : I → X → ℝ} {H T : ℝ}

/-- The sum of the absolute basis functions is at most `H`, and each has integral at most `T`. -/
def LocalizedFamily (μ : Measure X) (B : I → X → ℝ) (H T : ℝ) : Prop :=
  (∀ i, Measurable (B i)) ∧ (∀ᵐ x ∂μ, ∑ i, |B i x| ≤ H) ∧
    ∀ i, (∫ x, |B i x| ∂μ) ≤ T

theorem UnityBasis.localizedFamily_localized (h : UnityBasis μ B) (ht : ∀ i, (∫ x, |B i x| ∂μ) ≤ T)
    :
    LocalizedFamily μ B 1 T := by
  refine ⟨h.1,?_,ht⟩
  filter_upwards [h.2] with x hx
  simp only [abs_of_nonneg (hx.1 _),hx.2,le_refl]

omit [MeasurableSpace X] in
theorem synthesis_sq_le (u : I → ℝ) (x : X) (h : ∑ i, |B i x| ≤ H) :
    basisSeries B u x ^ 2 ≤ H*∑ i, (u i)^2*|B i x| := by
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => u i*B i x) (f := fun i => |B i x|) (g := fun i => (u i)^2*|B i x|)
    (fun i _ => abs_nonneg _) (fun i _ => by positivity) ?_).trans
      (mul_le_mul_of_nonneg_right h (by positivity))
  intro i _
  rw [mul_pow,mul_left_comm,← pow_two,sq_abs]

variable [IsFiniteMeasure μ]

theorem LocalizedFamily.integrable (h : LocalizedFamily μ B H T) (i : I) :
    Integrable (B i) μ := by
  apply Integrable.of_bound (h.1 i).aestronglyMeasurable H
  filter_upwards [h.2.1] with x hx
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun j => |B j x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans hx

theorem LocalizedFamily.sq (h : LocalizedFamily μ B H T) (hh : 0 ≤ H) (u : I → ℝ) :
    Integrable (fun x => basisSeries B u x ^ 2) μ ∧
    (∫ x, basisSeries B u x ^ 2 ∂μ) ≤ H*T*∑ i, (u i)^2 := by
  have hi (i : I) : Integrable (fun x => (u i)^2*|B i x|) μ :=
    (h.integrable i).abs.const_mul _
  have hf : Integrable (fun x => H*∑ i, (u i)^2*|B i x|) μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  have hm : Measurable (basisSeries B u) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (h.1 i)
  have ha : (fun x => basisSeries B u x ^ 2) ≤ᵐ[μ] fun x => H*∑ i, (u i)^2*|B i x| :=
    h.2.1.mono fun x hx => synthesis_sq_le u x hx
  have hg : Integrable (fun x => basisSeries B u x ^ 2) μ := by
    apply hf.mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [ha] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hg,(integral_mono_ae hg hf ha).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul,mul_comm T]
  exact mul_le_mul_of_nonneg_left (h.2.2 i) (sq_nonneg _)

omit [IsFiniteMeasure μ] in
theorem squareEnergy_eq_of_integrable {f : X → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    squareEnergy μ f = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)).symm

end NonparametricBayes

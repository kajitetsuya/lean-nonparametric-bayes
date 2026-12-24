/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Removing signed terms after averaging
GV (2017), Theorem 8.43, pp. 227–228. The nonnegative quantities
can take infinite values. Only the signed function must be integrable.
-/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {P : Measure X}

theorem log_parts_bound {f : X → ℝ} (hf : Integrable f P) {t : ℝ}
    (ht : 0 ≤ t) (h : (∫ x, f x ∂P) ≤ t) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂P) ≤ ENNReal.ofReal t +
      ∫⁻ x, ENNReal.ofReal (-f x) ∂P := by
  let g := fun x => max (-f x) 0
  have hg : Integrable g P := hf.neg.pos_part
  have hn (x) : 0 ≤ g x := le_max_right _ _
  have hp (x) : 0 ≤ f x + g x := by
    unfold g
    linarith [le_max_left (-f x) 0]
  have he (x) : ENNReal.ofReal (f x) = ENNReal.ofReal (f x + g x) := by
    unfold g
    rcases le_total (f x) 0 with hu|hu
    · rw [max_eq_left (neg_nonneg.mpr hu),add_neg_cancel,ENNReal.ofReal_zero]
      exact ENNReal.ofReal_eq_zero.mpr hu
    rw [max_eq_right (neg_nonpos.mpr hu),add_zero]
  have he' (x) : ENNReal.ofReal (-f x) = ENNReal.ofReal (g x) := by
    unfold g
    simp
  rw [lintegral_congr (f := fun x => ENNReal.ofReal (f x))
    (g := fun x => ENNReal.ofReal (f x + g x)) he,
    lintegral_congr (f := fun x => ENNReal.ofReal (-f x))
    (g := fun x => ENNReal.ofReal (g x)) he']
  have hi : Integrable (fun x => f x + g x) P := hf.add hg
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hp),
    ← ofReal_integral_eq_lintegral_ofReal hg (.of_forall hn),
    integral_add hf hg, ← ENNReal.ofReal_add ht (integral_nonneg hn)]
  exact ENNReal.ofReal_le_ofReal (add_le_add_left h _)

theorem signed_transfer [IsProbabilityMeasure P] {f : X → ℝ} (hf : Integrable f P)
    {t : ℝ} (ht : 0 ≤ t) (h : (∫ x, f x ∂P) ≤ t) {g a b : X → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hu : (∫⁻ x, a x ∂P) ≤ 1)
    {u m : ℝ≥0∞}
    (he : ∀ᵐ x ∂P, g x + 2 + ENNReal.ofReal (-f x) ≤
      a x + (m * b x + u) + ENNReal.ofReal (f x)) :
    (∫⁻ x, g x ∂P) + 1 ≤ u + ENNReal.ofReal t + m * ∫⁻ x, b x ∂P := by
  let N := ∫⁻ x, ENNReal.ofReal (-f x) ∂P
  have hn : N ≠ ∞ := (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hf.neg.2 |>.ne
  have h1 := lintegral_mono_ae he
  have hn' : AEMeasurable (fun x => ENNReal.ofReal (-f x)) P := hf.neg.aemeasurable.ennreal_ofReal
  rw [lintegral_add_right' _ hn',
    lintegral_add_right _ measurable_const,lintegral_add_right' _ hf.aemeasurable.ennreal_ofReal,
    lintegral_add_left ha,lintegral_add_right _ measurable_const,lintegral_const_mul _ hb,
    lintegral_const,lintegral_const,measure_univ,mul_one,mul_one] at h1
  have h2 := h1.trans (add_le_add (add_le_add hu le_rfl) (log_parts_bound hf ht h))
  apply ENNReal.le_of_add_le_add_right hn
  apply ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
  refine le_trans (le_of_eq ?_) (h2.trans_eq ?_) <;> unfold N <;> ring

end NonparametricBayes

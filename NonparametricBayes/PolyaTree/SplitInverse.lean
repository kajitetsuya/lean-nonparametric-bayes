/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeMoments

/-! # Reciprocal moments for a symmetric split
GV (2017), Theorem 7.1, pp. 165–166. One inverse moment
avoids log moment estimates in the KL support argument.
All finite alphabets are allowed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {A : Type*} [Fintype A]

theorem lintegral_dirichletLaw_le (i : A) {r : ℝ≥0} (hr : 2 ≤ r) :
    (∫⁻ p, ((Fintype.card A : ℝ≥0∞)*ENNReal.ofReal (p i))⁻¹
      ∂dirichletLaw (fun _ : A => r)) ≤ ENNReal.ofReal (Real.exp (2/(r:ℝ))) := by
  classical
  let a : A → ℝ≥0 := Function.update (fun _ => r) i (r-1)
  have h1 : 1 ≤ r := le_trans (by norm_num : (1:ℝ≥0) ≤ 2) hr
  have hi : a i = r-1 := Function.update_self _ _ _
  have hp : 0 < a i := by
    rw [hi]
    exact tsub_pos_of_lt (lt_of_lt_of_le (by norm_num) hr)
  have hu : Function.update a i (a i+1) = fun _ => r := by
    ext j
    by_cases h : j = i
    · subst j;simp [hi,tsub_add_cancel_of_le h1]
    simp [a,h]
  let d := (Fintype.card A : ℝ≥0∞)
  have hd : d ≠ 0 := by
    let _ : Nonempty A := ⟨i⟩
    unfold d
    exact_mod_cast (Fintype.card_ne_zero (α := A))
  have ht : d ≠ ∞ := ENNReal.natCast_ne_top _
  let f := fun p : A → ℝ => (d * ENNReal.ofReal (p i))⁻¹
  have h := dirichlet_weighted_eq a i hp (h := f) (by unfold f;fun_prop)
  rw [hu] at h
  have hb : (∫⁻ p, f p * ENNReal.ofReal (p i) ∂dirichletLaw a) ≤ d⁻¹ := by
    refine le_trans (lintegral_mono (g := fun _ => d⁻¹) ?_) (by simp)
    intro p
    change (d*ENNReal.ofReal (p i))⁻¹ * ENNReal.ofReal (p i) ≤ d⁻¹
    rw [ENNReal.mul_inv (.inl hd) (.inl ht),mul_assoc]
    exact (mul_le_mul' le_rfl (ENNReal.inv_mul_le_one _)).trans_eq (mul_one _)
  have hs : ((∑ j, a j : ℝ≥0) : ℝ≥0∞) ≤ d * r := by
    have he : (∑ j, a j) ≤ ∑ _ : A, r := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : j = i
      · rw [h,hi];exact tsub_le_self
      simp [a,h]
    simpa [d,nsmul_eq_mul] using ENNReal.coe_le_coe.mpr he
  have hh := (h.symm.le.trans (mul_le_mul' hb hs))
  rw [← mul_assoc,ENNReal.inv_mul_cancel hd ht,one_mul] at hh
  apply (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hp.ne' : (a i : ℝ≥0∞) ≠ 0)
    ENNReal.coe_ne_top).mp
  refine hh.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  rw [hi,NNReal.coe_sub h1,NNReal.coe_one]
  have hz : 1 ≤ 2/(r:ℝ) * (r-1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (r:ℝ))]
    linarith
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2/(r:ℝ)))
    (by linarith : 0 ≤ (r:ℝ)-1)]

end NonparametricBayes

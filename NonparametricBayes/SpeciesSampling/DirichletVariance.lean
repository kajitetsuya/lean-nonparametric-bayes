/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletMoments

/-! # Means and variances of weighted sums of Dirichlet vectors
GV (2017), Corollary G.4, p. 564, for the first and second moments. The beta marginals and the mixed moments (G.3) are not treated here. Zero parameters are allowed. The variance of a weighted sum is the weighted variance of the coefficients, divided by the total parameter plus one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.DirichletVariance

variable {I : Type*} [Fintype I] {a : I → ℝ≥0}

/-- The total parameter. -/
def totalShape (a : I → ℝ≥0) : ℝ := ∑ i, (a i : ℝ)

theorem ae_weights_eq_one (h : 0 < totalShape a) : ∀ᵐ p ∂dirichletLaw a, (∑ i, p i = 1) ∧ ∀ i,
    p i ∈ Icc (0 : ℝ) 1 := by
  have h₀ : ∃ i, 0 < a i := by
    by_contra! h₁
    exact h.ne' (Finset.sum_eq_zero fun i _ => by simp [le_antisymm (h₁ i) bot_le])
  filter_upwards [dirichletLaw_onFace h₀] with p hp
  exact ⟨hp.1,fun i => ⟨(hp.2 i).1,hp.1 ▸ Finset.single_le_sum (f := p) (fun k _ => (hp.2 k).1) (Finset.mem_univ i)⟩⟩

/-- The product moments of a Dirichlet vector. -/
theorem integrable_dirichletLaw_and_integral_dirichletLaw_eq [DecidableEq I] (h : 0 < totalShape a)
    (i j : I) : Integrable (fun p : I → ℝ => p i*p j) (dirichletLaw a) ∧
    ∫ p, p i*p j ∂dirichletLaw a = (a i+if i = j then 1 else 0)*a j/(totalShape a*(totalShape a+1)) := by
  have hb := ae_weights_eq_one h
  have hm : Measurable fun p : I → ℝ => p i*p j := by fun_prop
  have hi : Integrable (fun p : I → ℝ => p i*p j) (dirichletLaw a) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with p hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp.2 i).1,abs_of_nonneg (hp.2 j).1]
    exact (mul_le_mul (hp.2 i).2 (hp.2 j).2 (hp.2 j).1 zero_le_one).trans_eq (one_mul 1)
  refine ⟨hi,?_⟩
  have h₀ := lintegral_dirichletLaw_eq_update a i j
  have he : ∫⁻ p, ENNReal.ofReal (p i)*ENNReal.ofReal (p j) ∂dirichletLaw a = ENNReal.ofReal (∫ p, p i*p j ∂dirichletLaw a) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards [hb] with p hp using mul_nonneg (hp.2 i).1 (hp.2 j).1)]
    refine lintegral_congr_ae ?_
    filter_upwards [hb] with p hp using (ENNReal.ofReal_mul (hp.2 i).1).symm
  have h₂ : 0 ≤ ∫ p, p i*p j ∂dirichletLaw a := integral_nonneg_of_ae (by filter_upwards [hb] with p hp using mul_nonneg (hp.2 i).1 (hp.2 j).1)
  have h₃ : (((∑ k, a k : ℝ≥0) : ℝ≥0∞)).toReal = totalShape a := by
    rw [ENNReal.coe_toReal,NNReal.coe_sum]
    rfl
  have h₄ : ((Function.update a j (a j+1) i : ℝ≥0) : ℝ)*a j = (a i+if i = j then 1 else 0)*a j := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [he] at h₀
  have h₁ := congrArg ENNReal.toReal h₀
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₂,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),h₃,
    ENNReal.toReal_one,ENNReal.coe_toReal,ENNReal.coe_toReal,h₄,mul_assoc] at h₁
  exact (eq_div_iff (by positivity)).mpr h₁

/-- The weighted average of the coefficients. By `integral_dirichletLaw_eq_weightedMean`, it is the
mean of the weighted sum. -/
def weightedMean (a : I → ℝ≥0) (u : I → ℝ) : ℝ := (∑ i, a i*u i)/totalShape a

/-- The mean of a coordinate. -/
theorem coordinate_mean (h : 0 < totalShape a) (i : I) : Integrable (fun p : I → ℝ => p i) (dirichletLaw a) ∧ ∫ p, p i ∂dirichletLaw a = a i/totalShape a := by
  classical
  have hs : (fun p : I → ℝ => p i) =ᵐ[dirichletLaw a] fun p => ∑ j, p j*p i := by
    filter_upwards [ae_weights_eq_one h] with p hp
    rw [← Finset.sum_mul,hp.1,one_mul]
  refine ⟨(integrable_finsetSum _ fun j _ =>
      (integrable_dirichletLaw_and_integral_dirichletLaw_eq h j i).1).congr hs.symm,?_⟩
  rw [integral_congr_ae hs,
      integral_finsetSum _ fun j _ =>
        (integrable_dirichletLaw_and_integral_dirichletLaw_eq h j i).1]
  simp only [(integrable_dirichletLaw_and_integral_dirichletLaw_eq h _ i).2]
  rw [← Finset.sum_div,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_ite_eq' Finset.univ i,ite_eq_left (Finset.mem_univ i)]
  change (totalShape a+1)*a i/_ = _
  have h₁ : totalShape a+1 ≠ 0 := by positivity
  field_simp

/-- The mean of a weighted sum. -/
theorem integral_dirichletLaw_eq_weightedMean (h : 0 < totalShape a) (u : I → ℝ) : ∫ p, ∑ i,
    p i*u i ∂dirichletLaw a = weightedMean a u := by
  rw [integral_finsetSum _ fun i _ => (coordinate_mean h i).1.mul_const _]
  simp only [integral_mul_const,(coordinate_mean h _).2]
  unfold weightedMean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The exact variance of a weighted sum. -/
theorem integrable_sq_sum_and_integral_dirichletLaw_eq (h : 0 < totalShape a) (u : I → ℝ) :
    Integrable (fun p : I → ℝ => (∑ i, p i*u i-weightedMean a u)^2) (dirichletLaw a) ∧
    ∫ p, (∑ i, p i*u i-weightedMean a u)^2 ∂dirichletLaw a = (∑ i, a i*(u i-weightedMean a u)^2)/(totalShape a*(totalShape a+1)) := by
  classical
  let v (i : I) : ℝ := u i-weightedMean a u
  have hv : ∑ i, a i*v i = 0 := by
    simp only [v,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    change _-totalShape a*((∑ i, a i*u i)/totalShape a) = 0
    rw [mul_div_cancel₀ _ h.ne',sub_self]
  have hc : (fun p : I → ℝ => (∑ i, p i*u i-weightedMean a u)^2) =ᵐ[dirichletLaw a] fun p => ∑ i, ∑ j, v i*v j*(p i*p j) := by
    filter_upwards [ae_weights_eq_one h] with p hp
    have h₁ : ∑ i, p i*u i-weightedMean a u = ∑ i, v i*p i := by
      simp only [v,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hp.1,mul_one,mul_comm (u _)]
    rw [h₁,sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hi : Integrable (fun p : I → ℝ => ∑ i, ∑ j, v i*v j*(p i*p j)) (dirichletLaw a) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_dirichletLaw_and_integral_dirichletLaw_eq h i j).1.const_mul _
  refine ⟨hi.congr hc.symm,?_⟩
  rw [integral_congr_ae hc,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_dirichletLaw_and_integral_dirichletLaw_eq h i j).1.const_mul _]
  simp only
      [integral_finsetSum _ fun j _ =>
        (integrable_dirichletLaw_and_integral_dirichletLaw_eq h _ j).1.const_mul
          _,integral_const_mul,(integrable_dirichletLaw_and_integral_dirichletLaw_eq h _ _).2]
  have h₂ (i j : I) : v i*v j*((a i+if i = j then 1 else 0)*a j/(totalShape a*(totalShape a+1))) =
      (a i*v i*(a j*v j)+if i = j then a j*v i*v j else 0)/(totalShape a*(totalShape a+1)) := by split_ifs <;> ring
  simp only [h₂,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum,hv,mul_zero,zero_add]
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [v]
  ring

/-- If the squared coefficients are at most `B`, the variance is at most `B` divided by the total parameter plus one. -/
theorem variance_le (h : 0 < totalShape a) {u : I → ℝ} {B : ℝ} (hu : ∀ i, u i^2 ≤ B) :
    ∫ p, (∑ i, p i*u i-weightedMean a u)^2 ∂dirichletLaw a ≤ B/(totalShape a+1) := by
  rw [(integrable_sq_sum_and_integral_dirichletLaw_eq h u).2]
  have h₁ : ∑ i, a i*(u i-weightedMean a u)^2 = ∑ i, a i*u i^2-totalShape a*weightedMean a u^2 := by
    have h₂ : ∑ i, a i*u i = totalShape a*weightedMean a u := by unfold weightedMean; rw [mul_div_cancel₀ _ h.ne']
    have h₃ (i : I) : (a i : ℝ)*(u i-weightedMean a u)^2 = a i*u i^2-2*weightedMean a u*(a i*u i)+a i*weightedMean a u^2 := by ring
    simp only [h₃,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,h₂]
    change _+totalShape a*_ = _
    ring
  have h₄ : ∑ i, a i*u i^2 ≤ totalShape a*B := by
    unfold totalShape
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (a i).2
  have h₅ : ∑ i, a i*(u i-weightedMean a u)^2 ≤ totalShape a*B := by
    rw [h₁]
    nlinarith [mul_nonneg h.le (sq_nonneg (weightedMean a u))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ totalShape a+1)]

end NonparametricBayes.DirichletVariance

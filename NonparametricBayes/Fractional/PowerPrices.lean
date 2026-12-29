/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.HeadIntervals

/-! # Fractional price at all smoothness relations
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equation (13) and Theorem 1, PDF p. 6. Put b equal to the
lesser smoothness. This permits a single balance calculation on
both sides of the elbow, including equality.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
variable {ρ C p b α L V : ℝ}

theorem sum_range_le_massPrice (hb : 0 < b) (ha : b ≤ α) {J : ℕ} (hj : 0 < J)
    (n : ℕ) (C p L ρ : ℝ) :
    (∑ i ∈ Finset.range J, headCost C p α b L J ρ n i) ≤
    (J:ℝ)*(massPrice C p α b L J + (1/2+α)) + price ρ/2*n*J^(-(2*b)) := by
  have hx : 0 < (J:ℝ) := by positivity
  have he : (J:ℝ) * (powerScale b J)^2 = J^(-(2*b)) := by
    rw [powerScale,← rpow_mul_natCast hx.le,mul_comm,← rpow_add_one hx.ne']
    congr 1
    push_cast
    ring
  unfold headCost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,
    mul_left_comm (J:ℝ) (price ρ/2*n),he]
  linarith [mul_le_mul_of_nonneg_left (log_width_sum_le J hj) (by linarith : 0 ≤ 1/2+α)]

def headCoeff (C p L α _b : ℝ) := C*(1+(L+1)^p)+(1/2+α)

def costBound (C p L α b ρ V : ℝ) :=
  headCoeff C p L α b * 2^(1+p*(α-b)) + price ρ/2 + price ρ*(V+L^2)/(2*b)

def complexity (α b p : ℝ) := b + p*(α-b)/2

def dimension (α b p n : ℝ) := effective (complexity α b p) 0 n

theorem dim_pos (hb : 0 < b) (ha : b ≤ α) (hp : 0 < p) : 0 < complexity α b p :=
  add_pos_of_pos_of_nonneg hb (div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha)) (by norm_num))

theorem massPrice_le_headCoeff (hc : 0 ≤ C) (hp : 0 < p) (hl : 0 ≤ L)
    (hb : 0 < b) (ha : b ≤ α) {J x : ℝ} (hj : 1 ≤ J) (hu : J ≤ 2*x) :
    J*(massPrice C p α b L J+(1/2+α)) ≤
      headCoeff C p L α b * 2^(1+p*(α-b))*x^(1+p*(α-b)) := by
  have ht : 0 < x := by linarith
  have hz : 0 < J := by linarith
  have hα := hb.trans_le ha
  have hv : 0 ≤ p*(α-b) := mul_nonneg hp.le (sub_nonneg.mpr ha)
  have hh := one_le_rpow hj hv
  have hh' : 0 ≤ headCoeff C p L α b := by unfold headCoeff;positivity
  rw [mul_assoc,← mul_rpow (by norm_num) ht.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hz.le hu (by positivity : 0 ≤ 1+p*(α-b))) hh')
  rw [rpow_add hz,rpow_one,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hz.le
  rw [massPrice,mul_rpow (by positivity : 0 ≤ L+1) (rpow_nonneg hz.le _),← rpow_mul hz.le,mul_comm (α-b),headCoeff]
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C+(1/2+α))]

theorem massPrice_le_costBound (hc : 0 ≤ C) (hp : 0 < p) (hl : 0 ≤ L)
    (hb : 0 < b) (ha : b ≤ α) (hr : 0 < ρ) (hu : ρ < 1) (hv : 0 ≤ V)
    {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (he : x^(1+p*(α-b)) = n*x^(-(2*b)))
    {J : ℝ} (hj : 1 ≤ J) (hxj : x ≤ J) (hjx : J ≤ 2*x) :
    (J*(massPrice C p α b L J+(1/2+α)) + price ρ/2*n*J^(-(2*b))) +
      price ρ*n*(V+L^2)*(J^(-(2*b))/(2*b)) ≤
        costBound C p L α b ρ V * (n*x^(-(2*b))) := by
  have hρ := price_pos hr hu
  have h₁ := massPrice_le_headCoeff hc hp hl hb ha hj hjx
  rw [he] at h₁
  have hs := rpow_le_rpow_of_nonpos hx hxj (by linarith : -(2*b) ≤ 0)
  have h₂ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ price ρ/2*n)
  have h₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*b))
    (by positivity : 0 ≤ price ρ*n*(V+L^2))
  unfold costBound
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end NonparametricBayes.TemperedPosterior

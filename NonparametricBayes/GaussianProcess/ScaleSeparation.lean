/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SingleDesign
public import NonparametricBayes.GaussianProcess.GaussianTesting
public import NonparametricBayes.Testing.LocalTesting

/-! # Testing a normal scale uniformly over the means
GV (2017), Theorem 11.23, p. 323 and Lemma 2.7, pp. 20–21.
A scale gap gives a Hellinger lower bound regardless of the
mean vector. This permits product tests near any separated scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes
open Hellinger

theorem designVariance_ne {s : ℝ} (hs : 0 < s) : fixedNoiseVariance s ≠ 0 :=
  NNReal.coe_ne_zero.mp (sq_pos_of_pos hs).ne'

def normalScaleDistance (x y s t : ℝ) :=
  (hellingerSq (gaussianReal x (fixedNoiseVariance s)) (gaussianReal y (fixedNoiseVariance t))).toReal

theorem le_normalScaleDistance (x y : ℝ) {s t b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ b) (ht' : t ≤ b) :
    (s-t)^2 ≤ 2*b^2 * normalScaleDistance x y s t := by
  have hh := affinity_eq_normalOverlap x y (designVariance_ne hs) (designVariance_ne ht)
  unfold affinity normalOverlap at hh
  change 1 - normalScaleDistance x y s t / 2 =
    √(2 * √(s^2) * √(t^2) / (s^2+t^2)) * exp (-((x-y)^2)/(4*(s^2+t^2))) at hh
  rw [sqrt_sq hs.le,sqrt_sq ht.le] at hh
  let q := 2*s*t/(s^2+t^2)
  have hq : 0 ≤ q := by unfold q;positivity
  have hv : 1-normalScaleDistance x y s t/2 ≤ √q := by
    rw [hh]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have he : 1-q ≤ normalScaleDistance x y s t := by
    nlinarith [sq_nonneg (1-√q),sq_sqrt hq]
  have hi : (s^2+t^2)*(1-q) = (s-t)^2 := by
    unfold q
    field_simp
    ring
  have hn : 0 ≤ normalScaleDistance x y s t := ENNReal.toReal_nonneg
  rw [← hi]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by
      nlinarith [pow_le_pow_left₀ hs.le hs' 2,pow_le_pow_left₀ ht.le ht' 2]) hn)

theorem sq_mul_normalScaleDistance_le (x y : ℝ) {s t a : ℝ}
    (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) :
    a^2 * normalScaleDistance x y s t ≤ (x-y)^2 + 4*(s-t)^2 := by
  have hs' := ha.trans_le hs
  have ht' := ha.trans_le ht
  have hh := toReal_hellingerSq_le x y (designVariance_ne hs') (designVariance_ne ht')
  change normalScaleDistance x y s t ≤
    ((x-y)^2 + 4*(√(s^2)-√(t^2))^2)/(√(s^2)+√(t^2))^2 at hh
  rw [sqrt_sq hs'.le,sqrt_sq ht'.le,le_div_iff₀ (by positivity),mul_comm] at hh
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (by linarith : a ≤ s+t) 2)
    (show 0 ≤ normalScaleDistance x y s t from ENNReal.toReal_nonneg)).trans hh

variable {ι Θ : Type*} [Fintype ι]

/-- The law of independent normal observations with means `m` and common standard deviation `|s|`.
-/
def fixedRegressionLaw (m : ι → ℝ) (s : ℝ) :=
  normalProduct m (fun _ => fixedNoiseVariance s)

theorem isProbabilityMeasure_fixedRegressionLaw (m : ι → ℝ) (s : ℝ) :
    IsProbabilityMeasure (fixedRegressionLaw m s) := by unfold fixedRegressionLaw; infer_instance

attribute [local instance] isProbabilityMeasure_fixedRegressionLaw

theorem le_scale_separation_sum (m u : ι → ℝ) {s t b T : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ b) (ht' : t ≤ b)
    (hd : 1024*b^2*T ≤ Fintype.card ι*(s-t)^2) :
    512*T ≤ ∑ i, normalScaleDistance (m i) (u i) s t := by
  have hp := hs.trans_le hs'
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    le_normalScaleDistance (m i) (u i) hs ht hs' ht'
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*b^2 by positivity)
  linarith [hd.trans hh]

theorem scale_cell_sum_le (m u : ι → ℝ) {s t a T : ℝ}
    (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t)
    (hd : designSum m u + 4*Fintype.card ι*(s-t)^2 ≤ a^2*T) :
    ∑ i, normalScaleDistance (m i) (u i) s t ≤ T := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    sq_mul_normalScaleDistance_le (m i) (u i) ha hs ht
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
  have he : (∑ i, (m i-u i)^2) = designSum m u :=
    Finset.sum_congr rfl fun i _ => sub_sq_comm _ _
  rw [he] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith

theorem testable_regression_scale_test (m u : ι → ℝ) (q : Θ → ι → ℝ) (v : Θ → ℝ)
    {s t a b T : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : a ≤ t)
    (hs' : s ≤ b) (ht' : t ≤ b) (hT : 0 ≤ T)
    (hd : 1024*b^2*T ≤ Fintype.card ι*(s-t)^2)
    {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hk : ∀ θ ∈ A, K θ = fixedRegressionLaw (q θ) (v θ))
    (hv : ∀ θ ∈ A, a ≤ v θ)
    (hc : ∀ θ ∈ A, designSum u (q θ) + 4*Fintype.card ι*(t-v θ)^2 ≤ a^2*T) :
    Testable (fixedRegressionLaw m s) K A (ENNReal.ofReal (exp (-(32*T))))
      (ENNReal.ofReal (exp (-(32*T)))) := by
  have ht₀ := ha.trans_le ht
  have h₁ := le_scale_separation_sum m u hs ht₀ hs' ht' hd
  have h₂ := le_scale_separation_sum u m ht₀ hs ht' hs' (by rw [sub_sq_comm];exact hd) (T := T)
  have h := testable_product_ball
    (P := fun i => gaussianReal (m i) (fixedNoiseVariance s))
    (Q := fun i => gaussianReal (u i) (fixedNoiseVariance t)) (M := fun _ => volume)
    (fun i => gaussianReal_absolutelyContinuous _ (designVariance_ne hs))
    (fun i => gaussianReal_absolutelyContinuous _ (designVariance_ne ht₀))
    (K := K) (A := A) (fun θ i => gaussianReal (q θ i) (fixedNoiseVariance (v θ)))
    hk (fun θ hθ _ => gaussianReal_absolutelyContinuous _ (designVariance_ne (ha.trans_le (hv θ hθ))))
    (b := 32*T) (by unfold normalScaleDistance at h₁;linarith)
    (fun θ hθ => by
      have hh := scale_cell_sum_le u (q θ) ha ht (hv θ hθ) (hc θ hθ)
      unfold normalScaleDistance at hh h₂
      linarith)
    (c := 1) one_ne_zero ENNReal.one_ne_top
  simp only [inv_one,one_mul] at h
  exact h

end NonparametricBayes

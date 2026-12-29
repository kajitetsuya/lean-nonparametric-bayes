/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ScaleTesting

/-! # Joint KL and centered second moments with unknown scale
GV (2017), Lemma 2.7, pp. 20–21, and Theorem 11.23,
p. 323. Keep the dependence on the lower and upper scale
bounds explicit. All sums concern the full experiment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

def scaleCost (a b : ℝ) := 1/a^2 + 2*b^2/a^4

theorem scaleCost_nonneg (a b : ℝ) : 0 ≤ scaleCost a b := by
  unfold scaleCost
  positivity

theorem variance_gap_le {s t a b : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (s^2-t^2)^2 ≤ 4*b^2*(s-t)^2 := by
  have he : s+t ≤ 2*b := by linarith [hs.2,ht.2]
  rw [sq_sub_sq,mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by linarith [hs.1,ht.1]) he 2).trans_eq (by ring)) (sq_nonneg _)

theorem scale_log_le {s t a b : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (log (t^2/s^2)+s^2/t^2-1)/2 ≤ (2*b^2/a^4)*(s-t)^2 := by
  have hs' := ha.trans_le hs.1
  have ht' := ha.trans_le ht.1
  have hh : a^4 ≤ s^2*t^2 := by
    rw [show a^4 = a^2*a^2 by ring]
    gcongr <;> first | exact hs.1 | exact ht.1
  calc
    _ ≤ (t^2/s^2-1+s^2/t^2-1)/2 := by
      linarith [log_le_sub_one_of_pos (show 0 < t^2/s^2 by positivity)]
    _ = (s^2-t^2)^2/(2*(s^2*t^2)) := by field_simp; ring
    _ ≤ (4*b^2*(s-t)^2)/(2*a^4) :=
      div_le_div₀ (by positivity) (variance_gap_le ha hs ht) (by positivity)
        (mul_le_mul_of_nonneg_left hh zero_le_two)
    _ = _ := by ring

theorem normalScale_information (x y : ℝ) {s t a b : ℝ}
    (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    normalKL x y (fixedNoiseVariance s) (fixedNoiseVariance t) ≤ scaleCost a b*((x-y)^2+(s-t)^2) ∧
    normalVariance x y (fixedNoiseVariance s) (fixedNoiseVariance t) ≤ scaleCost a b*((x-y)^2+(s-t)^2) := by
  have hs' := ha.trans_le hs.1
  have ht' := ha.trans_le ht.1
  have hv : (x-y)^2/(2*t^2) ≤ (1/a^2)*(x-y)^2 := by
    rw [one_div,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [pow_le_pow_left₀ ha.le ht.1 2])
  have hb : s^2*(x-y)^2/(t^2)^2 ≤ (2*b^2/a^4)*(x-y)^2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (by nlinarith [pow_le_pow_left₀ hs'.le hs.2 2]) (sq_nonneg _))
      (by positivity) (by nlinarith [pow_le_pow_left₀ ha.le ht.1 4])
  have hd : (s^2-t^2)^2/(2*(t^2)^2) ≤ (2*b^2/a^4)*(s-t)^2 := by
    refine le_trans (b := (4*b^2*(s-t)^2)/(2*a^4)) ?_ (by exact le_of_eq (by ring))
    exact div_le_div₀ (by positivity) (variance_gap_le ha hs ht) (by positivity)
      (by nlinarith [pow_le_pow_left₀ ha.le ht.1 4])
  have hu : 0 ≤ (1/a^2)*((x-y)^2+(s-t)^2) := by positivity
  have hh := scale_log_le ha hs ht
  have he (v : ℝ) : (fixedNoiseVariance v:ℝ) = v^2 := rfl
  simp only [normalKL,normalVariance,he,scaleCost]
  constructor
  · linarith [show 0 ≤ (1/a^2)*(s-t)^2 by positivity,show 0 ≤ (2*b^2/a^4)*(x-y)^2 by positivity]
  linarith

attribute [local instance] isProbabilityMeasure_fixedRegressionLaw

theorem exists_regression_information {ι : Type*} [Fintype ι] (m u : ι → ℝ) {s t a b T : ℝ}
    (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h : scaleCost a b*(designSum m u+Fintype.card ι*(s-t)^2) ≤ T) :
    ∃ hf : FiniteKL (fixedRegressionLaw m s) (fixedRegressionLaw u t),
      (kl (fixedRegressionLaw m s) (fixedRegressionLaw u t)).toReal ≤ T ∧
      centeredLogMoment (fixedRegressionLaw m s) (fixedRegressionLaw u t) 2 hf ≤ ENNReal.ofReal T := by
  obtain ⟨hf,hk,hv⟩ := exists_normalProduct_information m u
    (fun _ => designVariance_ne (ha.trans_le hs.1)) (fun _ => designVariance_ne (ha.trans_le ht.1))
  have he : (∑ i, scaleCost a b*((m i-u i)^2+(s-t)^2)) ≤ T := by
    have hh : (∑ i, (m i-u i)^2) = designSum m u :=
      Finset.sum_congr rfl fun i _ => sub_sq_comm _ _
    rwa [← Finset.mul_sum,Finset.sum_add_distrib,hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine ⟨hf,hk.trans_le ?_,hv.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact (Finset.sum_le_sum fun i _ => (normalScale_information (m i) (u i) ha hs ht).1).trans he
  exact (Finset.sum_le_sum fun i _ => (normalScale_information (m i) (u i) ha hs ht).2).trans he

end NonparametricBayes

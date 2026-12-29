/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.RadiusCeiling
public import NonparametricBayes.Coverage.HeadInformation

/-! # Uniform bias bounds below the truth regularity
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The result applies to the full hyperrectangle, including all signs and arbitrary missing blocks.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
variable {k t : Seq} {n a p B β M : ℝ}

/-- The sequence `t` belongs to the hyperrectangle of smoothness `β` and squared radius `M`. -/
def rectangle (β M : ℝ) (t : Seq) := ∀ i, t i^2 ≤ M*(prior β i:ℝ)

def rectPrice (B β M : ℝ) := 2*(B^2*M+M)+M/(2*β)

theorem rect_summable (ht : rectangle β M t) (hb : 0 < β) :
    Summable fun i => t i^2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ht ((summable_prior hb).mul_left M)

theorem multiplier_anti (h : mild k p B) (hn : 0 < n) (i : ℕ) :
    Antitone fun a => multiplier k n a i := by
  intro a b hab
  change multiplier k n b i ≤ multiplier k n a i
  rw [multiplier_eq h.ne_zero hn,multiplier_eq h.ne_zero hn]
  exact div_le_div_of_nonneg_left hn.le (add_pos hn (precision_pos h.ne_zero a i))
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (freq_ge i) (by linarith)) (sq_nonneg _)))

theorem bias_mono (h : mild k p B) (hn : 0 < n) (t : Seq) (i : ℕ) :
    Monotone fun a => bias k t n a i^2 := by
  intro a b hab
  change bias k t n a i^2 ≤ bias k t n b i^2
  rw [bias,bias,mul_pow,mul_pow,neg_sq,neg_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (sub_nonneg.mpr (h.multiplier_mem_Ioc_zero hn a i).2)
    (sub_le_sub_left (multiplier_anti h hn i hab) _) 2) (sq_nonneg _)

theorem rect_head_le (h : mild k p B) (hn : 0 < n) (hb : 0 < β)
    (hM : 0 ≤ M) (ht : rectangle β M t) {i : ℕ} (hi : freq i ≤ effective β p n) :
    bias k t n β i^2 ≤ B^2*M*(effective β p n)^(-2*β)/effective β p n := by
  let N := effective β p n
  have hp : 0 < N := by unfold N effective;positivity
  have hx := zero_lt_one.trans_le (freq_ge i)
  have hn' := (h.multiplier_mem_Ioc_zero hn β i).2
  have hu : (multiplier k n β i*t i)^2 ≤ M*(prior β i:ℝ) := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [(h.multiplier_mem_Ioc_zero hn β i).1])).trans (ht i)
  rw [bias_eq h hn,div_pow]
  refine (mul_le_mul (div_le_div_of_nonneg_right (precision_sq_le h β i) (sq_nonneg n))
    hu (sq_nonneg _) (by positivity)).trans ?_
  rw [prior_coe,rpow_neg hx.le]
  have hd : 0 ≤ degree β p+2*p := by linarith [one_le_degree hb.le h.1,h.1]
  have hh := rpow_le_rpow hx.le hi hd
  calc
    _ = B^2*M*(freq i)^(degree β p+2*p)/n^2 := by field_simp
    _ ≤ B^2*M*N^(degree β p+2*p)/n^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (sq_nonneg _)
    _ = B^2*M*(N^(2*p)/n) := by
      rw [rpow_add hp,effective_rpow_eq hb.le h.1 hn]
      field_simp
    _ = _ := by rw [← rateSq_div_effective_eq_effective β p hn,rate_eq hb.le h.1 hn,mul_div_assoc]

theorem tsum_sq_bias_le_rectPrice (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (hM : 0 ≤ M) (ht : rectangle β M t) (ha : a ≤ β) :
    ∑' i, bias k t n a i^2 ≤ rectPrice B β M * rateSq β p n := by
  have hi := zero_lt_one.trans_le hn
  have hs (c : ℝ) : Summable fun i => bias k t n c i^2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (bias_sq_le h hi c t) (rect_summable ht hb)
  refine ((hs a).tsum_le_tsum (fun i => bias_mono h hi t i ha) (hs β)).trans ?_
  rw [rate_eq hb.le h.1 hi]
  exact tsum_le (dimension_range_bounds hb.le h.1 hn).1 hb (by positivity) hM (hs β)
    (fun _ hi' => rect_head_le h hi hb hM ht hi') (fun i _ => (bias_sq_le h hi β t i).trans (ht i))

end NonparametricBayes.AdaptiveCredibleBall

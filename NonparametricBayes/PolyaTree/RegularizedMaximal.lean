/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightCrossing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # An anytime concentration bound with a random denominator
Auxiliary result for GV (2017), Theorem 7.16, pp. 175–176.
The control variable dominates the squared centered increment.
The same estimate covers rare events and completely empty cells.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

theorem le_log_bet {z : ℝ} (hz : |z| ≤ 1/2) :
    z - 2*z^2 ≤ log (1+z) := by
  have hp : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,inv_eq_one_div] at h
  suffices he : 1/(1+z) ≤ 1-z+2*z^2 by linarith
  rw [div_le_iff₀ hp]
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith [(abs_le.mp hz).1])]

variable {X : Type*}

def regularizedAverage (f g : X → ℝ) (a : ℝ) (n : ℕ) (x : ℕ → X) :=
  (∑ i ∈ Finset.range n, f (x i)) / (2*a + ∑ i ∈ Finset.range n, g (x i))

theorem abs_regularizedAverage_le_one {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (x : ℕ → X) : |regularizedAverage f g a n x| ≤ 1 := by
  have hg : 0 ≤ ∑ i ∈ Finset.range n, g (x i) :=
    Finset.sum_nonneg fun _ _ => (abs_nonneg _).trans (h _)
  rw [regularizedAverage,abs_div,abs_of_pos (by positivity : 0 < 2*a + ∑ i ∈ Finset.range n, g (x i)),
    div_le_iff₀ (by positivity),one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ => h _).trans (le_add_of_nonneg_left (by positivity)))

theorem le_regularized_crosses {f g : X → ℝ} (hf : ∀ x, |f x| ≤ g x)
    (hg : ∀ x, g x ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioc (0:ℝ) 1)
    {x : ℕ → X} {n : ℕ} (hx : b ≤ regularizedAverage f g a n x) :
    ENNReal.ofReal (exp (a*b^2)) ≤
      ∏ i ∈ Finset.range n, ENNReal.ofReal (1+b/2*f (x i)) := by
  have hn (i) := (abs_nonneg (f (x i))).trans (hf (x i))
  have hb' := hb.1
  have hz (i) : |b/2 * f (x i)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < b/2)]
    nlinarith [(hf (x i)).trans (hg _),hb.2]
  have hp (i) : 0 < 1+b/2*f (x i) := by linarith [(abs_le.mp (hz i)).1]
  have h1 (i) : b/2*f (x i) - b^2/2*g (x i) ≤ log (1+b/2*f (x i)) := by
    refine le_trans ?_ (le_log_bet (hz i))
    have hs : (f (x i))^2 ≤ g (x i) := by
      have hv := hf (x i)
      nlinarith [hg (x i),sq_abs (f (x i)),abs_nonneg (f (x i))]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg b)]
  have hh := Finset.sum_le_sum (s := Finset.range n) fun i _ => h1 i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  have ht : 0 ≤ ∑ i ∈ Finset.range n, g (x i) := Finset.sum_nonneg fun i _ => hn i
  rw [regularizedAverage,le_div_iff₀ (by positivity)] at hx
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i).le)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.le_log_iff_exp_le (Finset.prod_pos fun i _ => hp i)).mp
  rw [Real.log_prod (fun i _ => (hp i).ne')]
  nlinarith [mul_le_mul_of_nonneg_left hx hb'.le]

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem regularized_maximal_le {f g : X → ℝ} (hf : ∀ x, |f x| ≤ g x) (hg : ∀ x, g x ≤ 1)
    (hm : Measurable f) (he : (∫ x, f x ∂P) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioc (0:ℝ) 1) :
    Measure.infinitePi (fun _ : ℕ => P) {x | ∃ n, b ≤ regularizedAverage f g a n x} ≤
      ENNReal.ofReal (exp (-(a*b^2))) := by
  let w := fun x => 1+b/2*f x
  have hfi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le ((hf x).trans (hg x)))
  have hi : Integrable w P := (integrable_const _).add (hfi.const_mul _)
  have hw : Measurable w := measurable_const.add (measurable_const.mul hm)
  have hn : ∀ᵐ x ∂P, 0 ≤ w x := by
    refine ae_of_all _ fun x => ?_
    unfold w
    nlinarith [(abs_le.mp ((hf x).trans (hg x))).1,hb.1,hb.2]
  have hu : (∫⁻ x, ENNReal.ofReal (w x) ∂P) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    unfold w
    rw [integral_add (integrable_const _) (hfi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul,he,mul_zero,add_zero,ENNReal.ofReal_one]
  have hv := measure_infinitePi_le_one hw.ennreal_ofReal hu (ENNReal.ofReal (exp (a*b^2)))
  rw [Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) hv
  rintro x ⟨n,hx⟩
  exact ⟨n,le_regularized_crosses hf hg ha hb hx⟩

end NonparametricBayes

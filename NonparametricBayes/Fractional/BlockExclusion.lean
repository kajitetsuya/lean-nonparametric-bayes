/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TemperedEscape

/-! # Lower rates by exclusion of the true block
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 2, PDF p. 7. On the good posterior event each
coefficient in a band is smaller than half the corresponding
positive true signal. The band need not contain any selected model.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_polynomialPrior
    isMarkovKernel_scalar
  isMarkovKernel_observe isMarkovKernel_array isMarkovKernel_directData isMarkovKernel_posterior

def tiny (β c : ℝ) := c/2 * (4:ℝ)^(-(1/2+β))

def anyLarge (g : ℕ → ℝ) (B : Finset ℕ) :=
  {f : ℕ → ℝ | ∃ i ∈ B, f i ∈ exceed (g i/2)}

theorem anyLarge_le (M : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (ρ : ℝ) (n : ℕ) (g : ℕ → ℝ) (B : Finset ℕ) {v : ℝ≥0∞}
    (h : ∀ i ∈ B, (∫⁻ z, scalar (M i) ρ (√(n:ℝ)) z (exceed (g i/2))
      ∂observe (√(n:ℝ)) (g i)) ≤ v) :
    (∫⁻ y, posterior M ρ n y (anyLarge g B) ∂directData n g) ≤ B.card * v := by
  let A := fun i => exceed (g i/2)
  let R := fun i => scalar (M i) ρ (√(n:ℝ))
  have hm (i) : Measurable fun z => R i z (A i) := (R i).measurable_coe (measurableSet_exceed _)
  have he (y : ℕ → ℝ) : posterior M ρ n y (anyLarge g B) ≤ ∑ i ∈ B, R i (y i) (A i) := by
    have hh : anyLarge g B = ⋃ i ∈ B, (fun f : ℕ → ℝ => f i) ⁻¹' A i := by
      ext f; simp [anyLarge,A]
    rw [hh]
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => (measurePreserving_eval_infinitePi
      (fun j => R j (y j)) i).measure_preimage (measurableSet_exceed _).nullMeasurableSet
  refine (lintegral_mono he).trans ?_
  rw [lintegral_finsetSum (f := fun i (y : ℕ → ℝ) => R i (y i) (A i)) B
    (fun i _ => (hm i).comp (measurable_pi_apply i))]
  refine le_trans (Finset.sum_le_sum (g := fun _ => v) ?_) (by simp [nsmul_eq_mul])
  intro i hi
  exact ((measurePreserving_eval_infinitePi (fun j => observe (√(n:ℝ)) (g j)) i).lintegral_comp
    (hm i)).trans_le (h i hi)

variable {α β p c : ℝ}

theorem ofReal_tiny_le_sequenceDistance {n : ℕ} (hx : 0 < (n:ℝ)) (hb : 0 < β)
    (ha : β < α) (hp : 0 < p) (hu : p ≤ 1) (hc : 0 < c)
    {f : ℕ → ℝ} (hf : f ∉ anyLarge (saturated β c) (bandIndex (complexity α β p) n)) :
    ENNReal.ofReal (tiny β c * scaleRate α β p n) ≤ sequenceDistance (saturated β c) f := by
  let x := dimension α β p n
  let B := bandIndex (complexity α β p) n
  let m := c/2 * powerScale β (4*x)
  have hx' : 0 < x := by unfold x dimension effective;positivity
  have he (i) (hi : i ∈ B) : m^2 ≤ (f i-saturated β c i)^2 := by
    obtain ⟨_,_,hk,_,_⟩ := band_parameters hb ha hp (by linarith : p ≤ 2) (by exact_mod_cast hx) i hi
    have hz : |f i| ≤ saturated β c i/2 :=
      le_of_not_gt fun h => hf ⟨i,hi,h⟩
    have ht : powerScale β (4*x) ≤ powerScale β (freq i) :=
      rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (freq_ge _)) hk (by linarith)
    have hh : m ≤ |f i-saturated β c i| := by
      unfold saturated at *
      unfold m
      nlinarith [le_abs_self (f i),neg_le_abs (f i-c*powerScale β (freq i))]
    exact (pow_le_pow_left₀ (by unfold m powerScale;positivity) hh 2).trans_eq (sq_abs _)
  have hJ : x ≤ B.card := by unfold B;rw [band_card];exact Nat.le_ceil _
  have ht : (tiny β c * scaleRate α β p n)^2 = x*m^2 := by
    have hm : m = tiny β c * x^(-(1/2+β)) := by
      rw [show m = c/2*powerScale β (4*x) from rfl,powerScale,
        mul_rpow (by norm_num) hx'.le,tiny,mul_assoc]
    change (tiny β c * x^(-β))^2 = _
    rw [hm,mul_pow,mul_pow,mul_left_comm x,← rpow_mul_natCast hx'.le,
      ← rpow_mul_natCast hx'.le,mul_comm x,← rpow_add_one hx'.ne']
    congr 2
    push_cast
    ring
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),ENNReal.rpow_two,
    ENNReal.rpow_two,sequenceDistance_sq,← ENNReal.ofReal_pow
      (by unfold tiny scaleRate dimension effective;positivity),ht]
  refine le_trans ?_ (sum_le_tsum B)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hJ (sq_nonneg _)).trans ?_)
  exact le_trans (by simp [nsmul_eq_mul] : (B.card:ℝ)*m^2 ≤ ∑ _i ∈ B, m^2)
    (Finset.sum_le_sum he)

end NonparametricBayes.TemperedPosterior
